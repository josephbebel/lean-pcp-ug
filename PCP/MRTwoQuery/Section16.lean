import PCP.MRTwoQuery.LDRC
import PCP.Composition.PaperSoundness
import Probability.Events.ProductConditioning
import PCP.MRTwoQuery.TreePath
import PCP.MRTwoQuery.RMRRTreeReader
import PCP.MRTwoQuery.PointListDecoding

/-!
# Section 16 / Lemma 8.8 / Lemma 16.1: RM-RR ∘ RM-RPR composition

This module formalizes the Section-16 composition (Moshkovitz–Raz, *Two-query PCP with
subconstant error*) of an **outer** right-regular Reed–Muller right-reader (RM-RR)
construction algorithm with an **inner** Reed–Muller right+point-reader (RM-RPR) construction
algorithm into a composed RM-RR reader (`RightReaderLDRC` / `RMRRConstructionAlgorithm`).

It is the §16 analog of the §18 composition (`PCP.MRTwoQuery.Section18`), without the
Hadamard/diamond/tree-SAT-𝕃 layer: the inner here is a plain `RMRPRConstructionAlgorithm`
(`RightPointReaderLDRC`, exposing the Def-7.6 point evaluation `pnt`/`evalp`),
*not* an `RM ⋄ Had`-LR.  Concretely, relative to §18:

* the composed graph's left/right vertices and edges are the same `A_out × A_in`,
  `B_out × B_in`, `Σ e_out, E_in^{b_out}` stitching (paper step 4);
* there is **no** `𝕃`-subfield, `randomPoint`, or concatenated-code data; the
  inner-code distance is the plain Reed-Muller `1 − d₁'/|𝔽|`;
* the inner instance is keyed by the **outer right vertex** `b_out` (the inner
  RM-RPR reads the *queried points of `b_out`*), whereas the §18
  inner LR is keyed by `⟨a_out, ξ_out⟩`;
* the output is a `RMRRConstructionAlgorithm` (a right reader producing an RM-RR),
  not an `EdgeReadingLDRCConstructionAlgorithm`.

The numeric core of Lemma 16.1 is `Lemma161CompositionInput` / `…Output` and the
`lemma161DeltaMin` / `lemma161ListMax` helpers in `PCP.MRTwoQuery.LDRC`.  This file adds the
composed graph and composed reader, the structural lemmas, and the list-decoding argument
after Proposition 16.2: inner-list padding, the outer list-decoding calls at `δ_out`, the
`(i₀,j₀)` union, and the numeric absorption into the composed soundness constant.

The §16 soundness argument is proved here from the definitions: the read identity
(`section16_readBridge`), the Proposition 16.3 projection step, the Proposition 16.4 greedy
cover, the Def-7.5 completion, the Proposition 16.2 cover, and the final composed list-decoding
law.
-/

namespace PCP.MRTwoQuery
section

noncomputable section



/--
The complete input data for the §16 composition (Lemma 8.8 / Lemma 16.1): the
numeric `Lemma161CompositionInput`; its `outerTree` field supplies the
Def-7.5 view of the outer RM-RR used by the queried-point construction and
the composed tree-SAT predicate.
-/
structure Section16CompositionInput where
  numeric : Lemma161CompositionInput

namespace Section16CompositionInput

variable (input : Section16CompositionInput)

/-- View a numeric Lemma 16.1 input as the §16 construction input. -/
def ofLemma161 (numeric : Lemma161CompositionInput) : Section16CompositionInput where
  numeric := numeric

/-- The outer RM-RR construction algorithm of the composition. -/
abbrev outer : RMRRConstructionAlgorithm := input.numeric.outer

/-- The inner RM-RPR construction algorithm of the composition. -/
abbrev inner : RMRPRConstructionAlgorithm := input.numeric.inner

/-- The Def-7.5 tree-reader structure of the outer RM-RR. -/
abbrev outerTree : RMRRTreeReaderData input.numeric.outer := input.numeric.outerTree

/-- The Def-7.5(1) tree-reader structure of the inner RM-RPR (paper Def 7.6(1)
→ Def 7.5(1)): the depth-1 value-consistency law over the inner `Value` carrier,
supplying the §16 composed `sat_treeSat_iff`'s final inner level. -/
abbrev innerTree : RMRPRTreeReaderData input.numeric.inner := input.numeric.innerTree

end Section16CompositionInput

/-- The depth-`h` node on a §16 outer satisfiability-tree path.  The paper's
tree has depth `depth_out`; the reader stores the same depth in each
`treeShape`, with `treeShape_depth_eq` supplying the transport. -/
def section16TreeNodeAt (input : Section16CompositionInput)
    (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf tuple).evalGraph.graph.A)
    (leaf : (input.outerTree.treeShape tuple a).Leaf)
    (h : Fin input.numeric.outer.params.depth) :
    (input.outerTree.treeShape tuple a).Node :=
  (input.outerTree.treeShape tuple a).nodeAt leaf
    ⟨h.1, by
      rw [input.outerTree.treeShape_depth_eq tuple a]
      exact Nat.lt_succ_of_lt h.2⟩

/-- The output promised by the §16 composition (Lemma 8.8 / Lemma 16.1), stated
against the geometric input.  All numeric bounds are phrased through
`input.numeric` so the `Lemma161CompositionOutput` formulas apply verbatim. -/
structure Section16CompositionOutput (input : Section16CompositionInput) where
  algorithm : RMRRConstructionAlgorithm
  /-- The Def-7.5 tree-reader data of the composed RM-RR (paper step 8). -/
  outputTree : RMRRTreeReaderData algorithm
  source_eq : algorithm.source = input.numeric.outer.source
  /-- The composed source DOMAIN is the outer source domain verbatim. -/
  sourceDomain_eq : algorithm.sourceDomain = input.numeric.outer.sourceDomain
  /-- The composed target domain is the inner target domain
  verbatim (`section16ComposedAlgorithm.targetDomain := input.numeric.inner.targetDomain`,
  `rfl`).  This is the §9.5 analog of `sourceDomain_eq`: it lets the §9.5 realization read the
  composed (= §9.3 outer) target domain off the composed output, as required by the
  realization's `outerTargetDomain_eq_rmCode` field. -/
  targetDomain_eq : algorithm.targetDomain = input.numeric.inner.targetDomain
  target_eq : algorithm.target = input.numeric.inner.target
  tupleArity_eq : algorithm.tupleArity = input.numeric.outer.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.numeric.outer.tupleCount
  size_le :
    algorithm.params.size ≤ input.numeric.outer.params.size * input.numeric.inner.params.size
  block_eq :
    algorithm.params.block = input.numeric.outer.params.degLeft * input.numeric.inner.params.block
  degLeft_eq :
    algorithm.params.degLeft
      = input.numeric.outer.params.degLeft * input.numeric.inner.params.degLeft
  degRight_eq :
    algorithm.params.degRight
      = input.numeric.outer.params.degRight * input.numeric.inner.params.degRight
  depth_eq : algorithm.params.depth = input.numeric.outer.params.depth + 1
  deltaMin_eq :
    algorithm.quality.deltaMin =
      lemma161DeltaMin input.numeric.b₁ input.numeric.b₂ input.numeric.outer.quality.deltaMin
        input.numeric.inner.quality.deltaMin input.numeric.outer.target.decodingDegree
        input.numeric.outer.target.fieldCard
  listMax_eq :
    ∀ δ : ℝ,
      algorithm.quality.listMax.bound δ =
        lemma161ListMax input.numeric.b₁ input.numeric.b₂
          input.numeric.outer.quality.listMax.bound δ

namespace Section16CompositionOutput

/-- Forget the geometric §16 wrapper and view the modular composition output as
the numeric Lemma 16.1 output. -/
def toLemma161 {input : Section16CompositionInput}
    (out : Section16CompositionOutput input) :
    Lemma161CompositionOutput input.numeric where
  algorithm := out.algorithm
  outputTree := out.outputTree
  source_eq := out.source_eq
  sourceDomain_eq := out.sourceDomain_eq
  targetDomain_eq := out.targetDomain_eq
  target_eq := out.target_eq
  tupleArity_eq := out.tupleArity_eq
  tupleCount_eq := out.tupleCount_eq
  size_le := out.size_le
  block_eq := out.block_eq
  degLeft_eq := out.degLeft_eq
  degRight_eq := out.degRight_eq
  depth_eq := out.depth_eq
  deltaMin_eq := out.deltaMin_eq
  listMax_eq := out.listMax_eq

end Section16CompositionOutput

/--
The uniform inner RM-RPR structure used in §16 step 3.

The paper's inner point reader is not merely fiber-regular over its point
association: it is **uniform in structure** across the outer right vertices,
with fixed carriers `A_in`, `B_in`, `Ω_in`, fixed left alphabet
`Σ_{A_in}`, and a fixed point associator `pnt_in : A_in → D₁`.
`RMRPRConstructionAlgorithm` carries this structural uniformity; this
record is the §16 view of that data, used by the local finite
counting lemmas.
-/
structure Section16InnerUniformData (input : Section16CompositionInput) where
  /-- The uniform inner left alphabet `Σ_{A_in}`. -/
  innerSigmaA : FunctionDomain
  /-- The uniform inner left-vertex set `A_in`. -/
  innerA : Type
  /-- `A_in` is finite. -/
  innerAFintype : Fintype innerA
  /-- The uniform inner right-vertex set `B_in`. -/
  innerB : Type
  /-- `B_in` is finite. -/
  innerBFintype : Fintype innerB
  /-- `B_in` has decidable equality. -/
  innerBDecEq : DecidableEq innerB
  /-- `A_in` has decidable equality. -/
  innerADecEq : DecidableEq innerA
  /-- The uniform inner label set `Ω_in`. -/
  innerOmega : Type
  /-- `Ω_in` is finite. -/
  innerOmegaFintype : Fintype innerOmega
  /-- Per-instance identification of concrete inner `A`-vertices with `A_in`. -/
  innerAEquiv :
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
        input.numeric.inner.sourceDomain.Point) →
      (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.A ≃ innerA
  /-- The fixed inner point associator `pnt_in : A_in → D₁`. -/
  innerPointAssoc : innerA → input.numeric.inner.sourceDomain.Point
  /-- Concrete inner point maps agree with the uniform point associator. -/
  innerPointAssoc_uniform :
    ∀ (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
          input.numeric.inner.sourceDomain.Point)
      (a : (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.A),
      (input.numeric.inner.instanceOf tuple).evalGraph.point a =
        innerPointAssoc (innerAEquiv tuple a)
  /-- Per-instance identification of concrete inner `B`-vertices with `B_in`. -/
  innerBEquiv :
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
        input.numeric.inner.sourceDomain.Point) →
      (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.B ≃ innerB
  /-- Per-instance identification of decoded left alphabets with `Σ_{A_in}`. -/
  innerSigmaAEquiv :
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
        input.numeric.inner.sourceDomain.Point) →
      (input.numeric.inner.instanceOf tuple).SigmaA.Decoded ≃ innerSigmaA.Decoded
  /-- Per-instance identification of label sets with `Ω_in`. -/
  innerLabelEquiv :
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
        input.numeric.inner.sourceDomain.Point) →
      (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.Omega ≃ innerOmega
  /-- The fixed inner projection map. -/
  innerProj : innerA → innerSigmaA.Decoded → innerOmega → input.numeric.inner.targetDomain.Decoded
  /-- Concrete inner projections agree with the fixed projection. -/
  innerProj_uniform :
    ∀ (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
          input.numeric.inner.sourceDomain.Point)
      (a : (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.A)
      (σ : (input.numeric.inner.instanceOf tuple).SigmaA.Decoded)
      (ξ : (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.Omega),
      (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.proj a σ ξ =
        innerProj (innerAEquiv tuple a) (innerSigmaAEquiv tuple σ) (innerLabelEquiv tuple ξ)

namespace Section16InnerUniformData

variable {input : Section16CompositionInput}

/-- The §16 inner uniform structure supplied directly by the inner
`RMRPRConstructionAlgorithm`. -/
def ofInput (input : Section16CompositionInput) : Section16InnerUniformData input where
  innerSigmaA := input.numeric.inner.uniform.sigmaA
  innerA := input.numeric.inner.uniform.A
  innerAFintype := input.numeric.inner.uniform.fintypeA
  innerB := input.numeric.inner.uniform.B
  innerBFintype := input.numeric.inner.uniform.fintypeB
  innerBDecEq := input.numeric.inner.uniform.decEqB
  innerADecEq := input.numeric.inner.uniform.decEqA
  innerOmega := input.numeric.inner.uniform.Omega
  innerOmegaFintype := input.numeric.inner.uniform.fintypeOmega
  innerAEquiv := input.numeric.inner.uniform.aEquiv
  innerPointAssoc := input.numeric.inner.uniform.pointAssoc
  innerPointAssoc_uniform := input.numeric.inner.uniform.pointAssoc_uniform
  innerBEquiv := input.numeric.inner.uniform.bEquiv
  innerSigmaAEquiv := input.numeric.inner.uniform.sigmaAEquiv
  innerLabelEquiv := input.numeric.inner.uniform.labelEquiv
  innerProj := input.numeric.inner.uniform.proj
  innerProj_uniform := input.numeric.inner.uniform.proj_uniform

/-- The uniform point associator inherits the constant fiber size carried by the
concrete inner RM-RPR instances. -/
theorem pointAssoc_regular (uniform : Section16InnerUniformData input)
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point)
    (p : input.numeric.inner.sourceDomain.Point) :
    letI := uniform.innerAFintype
    Fintype.card {a : uniform.innerA // uniform.innerPointAssoc a = p} =
      input.numeric.inner.pointAssociationMultiplicity := by
  classical
  let := uniform.innerAFintype
  rw [← input.numeric.inner.output_pointAssociation_regular tuple p]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun x =>
        ⟨(uniform.innerAEquiv tuple).symm x.1, by
          calc
            (input.numeric.inner.instanceOf tuple).evalGraph.point
                ((uniform.innerAEquiv tuple).symm x.1)
                = uniform.innerPointAssoc
                    (uniform.innerAEquiv tuple ((uniform.innerAEquiv tuple).symm x.1)) :=
                  uniform.innerPointAssoc_uniform tuple ((uniform.innerAEquiv tuple).symm x.1)
            _ = uniform.innerPointAssoc x.1 := by rw [Equiv.apply_symm_apply]
            _ = p := x.2⟩
      invFun := fun y =>
        ⟨uniform.innerAEquiv tuple y.1, by
          rw [← uniform.innerPointAssoc_uniform tuple y.1]
          exact y.2⟩
      left_inv := by
        intro x
        ext
        exact Equiv.apply_symm_apply (uniform.innerAEquiv tuple) x.1
      right_inv := by
        intro y
        ext
        exact Equiv.symm_apply_apply (uniform.innerAEquiv tuple) y.1 }

/-- The inner RM-RPR uniform structure has the point-association fiber regularity
needed by §16. -/
theorem ofInput_pointAssoc_regular (input : Section16CompositionInput)
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point)
    (p : input.numeric.inner.sourceDomain.Point) :
    letI := input.numeric.inner.uniform.fintypeA
    Fintype.card {a : input.numeric.inner.uniform.A //
        input.numeric.inner.uniform.pointAssoc a = p} =
      input.numeric.inner.pointAssociationMultiplicity := by
  simpa [ofInput] using
    (RMRPRUniformStructure.pointAssoc_regular input.numeric.inner.uniform
      input.numeric.inner.pointAssociationMultiplicity
      input.numeric.inner.output_pointAssociation_regular tuple p)

end Section16InnerUniformData

/--
The **geometric realization data** of the §16 composition (the analog of §18's
`Section18Geometry`, without the Hadamard/`𝕃`-subfield/`randomPoint`/concat-code
fields — the inner code distance is the plain Reed-Muller `1 − d₁'/|𝔽|`).

Because the framework keeps domains abstract (`FunctionDomain.Point` is an opaque
type and `ReedMullerDomainProfile` is purely numeric), the paper's geometric
`𝔽^w` view of the queried points cannot be *derived* from the outer/inner
readers — it must be *supplied* as additional data.

The fields, keyed to the paper's queried-point construction:

* `innerSourceEquiv` — the inner source point space `D₁` is the outer target
  point space `𝔽^w` (the profiles match by `inner_source_eq`; this identifies the
  abstract Lean types);
* `innerValueEquiv` — the inner source values and the outer target values are
  both `𝔽`; composed-source values are then identified by the outer reader's
  `valueEquiv`;
* completeness codeword data + consistency specs, supplied as data exactly as in
  §18 (they are used only to prove completeness/soundness of the composed graph,
  not to build it).
-/
structure Section16Geometry (input : Section16CompositionInput) where
  /-- `D₁ = 𝔽^w`: the inner source point space is the outer target point space. -/
  innerSourceEquiv : input.numeric.inner.sourceDomain.Point ≃ input.numeric.outer.targetDomain.Point
  /-- The inner source values and the outer target values are both `𝔽`. -/
  innerValueEquiv : input.numeric.inner.sourceDomain.Value ≃ input.numeric.outer.targetDomain.Value
  /-- The inner target values and the outer source values are both `𝔽`.  Supplies
  the composed RM-RR reader's `valueEquiv` (target-to-source value
  identification, Def 7.5). -/
  targetValueEquiv :
    input.numeric.inner.targetDomain.Value ≃ input.numeric.outer.sourceDomain.Value
  /-- The inner target point space `D₂ = 𝔽^{w'}` is nonempty (Reed-Muller domains
  have a nonempty point space).  Used to populate the composed reader's abstract
  ancestor/query point data (Def 7.5(4)). -/
  innerTargetPointNonempty : Nonempty input.numeric.inner.targetDomain.Point
  /-- The inner label set `Ω_in` is nonempty (every RM-RPR reader has at least one
  uniform label, paper Lemma 9.2 output).  Used as the `Nonempty` branch
  witness for the §16 composed tree's `Ω_in`-branched final level (paper Lemma 16.1
  step 8): the depth-1 sub-tree placed at each outer leaf branches
  over the inner labels. -/
  innerOmegaNonempty : Nonempty input.numeric.inner.uniform.Omega
  /-- The Reed-Muller codeword associated with an inner-source decoded message
  (`C_{B_out,i}(b_out) := f_{b_out,i}`): each inner
  list-decoded message is identified with an outer-target decoded message.  The
  point/value equivalences above identify the carriers; this field records the
  decoded-set transport, which is opaque in `FunctionDomain`. -/
  innerMsgToOuterTarget :
    input.numeric.inner.sourceDomain.Decoded → input.numeric.outer.targetDomain.Decoded
  /-- The `degright_out · depth_out` edge queried points of `b_out`: for each `b_out` and slot index
  in `Fin (degright_out·depth_out)`, the point `x⃗ ∈ 𝔽^w` queried by an edge coming into `b_out`,
  carried into the inner source point space. -/
  edgeQueriedPoint :
    (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
        input.numeric.outer.sourceDomain.Point) →
      (input.numeric.outer.instanceOf tuple).evalGraph.graph.B →
      Fin (input.numeric.outer.params.degRight * input.numeric.outer.params.depth) →
      input.numeric.inner.sourceDomain.Point
  /-- The edge-query block slot corresponding to the point
  `P_{a_out,label(e_out)}(h)` queried by an outer edge `e_out` (paper step 2,
  edge queried points). -/
  edgePathSlot :
    (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
        input.numeric.outer.sourceDomain.Point) →
      (e_out : (input.numeric.outer.instanceOf tuple).evalGraph.graph.Edge) →
      Fin input.numeric.outer.params.depth →
        Fin (input.numeric.outer.params.degRight * input.numeric.outer.params.depth)
  /-- The value of an inner target word at an inner tuple slot, transported by
  the inner RM-RPR evaluator.  The abstract `RightPointReaderLDRC` exposes this
  as `eval` on right vertices rather than as a standalone evaluating-point map;
  this field names the paper's evaluating-point value. -/
  innerEvalAtSlot :
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
        input.numeric.inner.sourceDomain.Point) →
      input.numeric.inner.targetDomain.Decoded → Fin input.numeric.inner.tupleArity →
        input.numeric.inner.sourceDomain.Value
  /-- The named slot evaluator agrees with the inner reader's right-side
  evaluation for every inner right vertex (paper step 3, evaluating points of
  `b_out`). -/
  innerEvalAtSlot_eq :
    ∀ (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
          input.numeric.inner.sourceDomain.Point)
      (b : (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.B)
      (σ : input.numeric.inner.targetDomain.Decoded)
      (j : Fin input.numeric.inner.tupleArity),
      innerEvalAtSlot tuple σ j =
        (input.numeric.inner.instanceOf tuple).evalGraph.base.eval b σ j
  /-- The inner-source codeword for the RIGHT side of `b_out`: the inner RM-RPR encoding of
  `C_{B_out}(b_out)`, supplied as a function of the composed source codeword.  The left side
  of the composed encoded label uses the same codeword for the outer edge slot whose endpoint
  is `b_out`. -/
  innerCodeword :
    (f : input.numeric.outer.sourceDomain.Encoded) →
      (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
        input.numeric.outer.sourceDomain.Point) →
      (input.numeric.outer.instanceOf tuple).evalGraph.graph.B →
        input.numeric.inner.sourceDomain.Encoded
  /-- Reading consistency in the §16 encoding proof: evaluating
  the inner codeword of `b_out` at the `q`-th vertex queried point gives, after
  value transport, the value of the composed codeword at the outer tuple point. -/
  reading_consistency :
    ∀ (f : input.numeric.outer.sourceDomain.Encoded)
      (tupleD' : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
        input.numeric.outer.sourceDomain.Point)
      (b_out : (input.numeric.outer.instanceOf tupleD').evalGraph.graph.B)
      (q : Fin input.numeric.outer.tupleArity),
      input.outerTree.valueEquiv
          (innerValueEquiv
            ((FunctionDomain.encodedToDecoded input.numeric.inner.sourceDomain
                (innerCodeword f tupleD' b_out)).1
              (innerSourceEquiv.symm
                (input.outerTree.targetEvalPoints tupleD' b_out q)))) =
        f.1 (tupleD'
          ((input.numeric.outer.instanceOf tupleD').evalGraph.tupleIndex b_out) q)
  /-- Satisfaction consistency in the §16 encoding proof.  For
  a fixed outer left vertex and inner point vertex there is a node-value table
  for the copied outer satisfiability tree.  The edge-path entries are read from
  the codeword of the corresponding outgoing `b_out`; the leaf entries are the
  same codeword evaluated at `pnt_in(a_in)`. -/
  satisfaction_consistency :
    ∀ (f : input.numeric.outer.sourceDomain.Encoded)
      (tupleD' : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
        input.numeric.outer.sourceDomain.Point)
      (a_out : (input.numeric.outer.instanceOf tupleD').evalGraph.graph.A)
      (a_in : input.numeric.inner.uniform.A),
      ∃ nodeVal : (input.outerTree.treeShape tupleD' a_out).Node →
          input.numeric.outer.targetDomain.Value,
        (∀ (i_out : Fin input.numeric.outer.params.degLeft)
            (_xi_in : input.numeric.inner.uniform.Omega)
            (h : Fin input.numeric.outer.params.depth),
          let e_out := ((input.outerTree.outEdges tupleD' a_out) i_out).1
          let b_out := (input.numeric.outer.instanceOf tupleD').evalGraph.graph.right e_out
          innerValueEquiv
            ((FunctionDomain.encodedToDecoded input.numeric.inner.sourceDomain
                (innerCodeword f tupleD' b_out)).1
              (edgeQueriedPoint tupleD' b_out (edgePathSlot tupleD' e_out h))) =
            nodeVal ((input.outerTree.treeShape tupleD' a_out).nodeAt
              (input.outerTree.omegaToLeaf tupleD' a_out
                (input.outerTree.readerOmega tupleD'
                  ((input.numeric.outer.instanceOf tupleD').evalGraph.graph.label e_out)))
              ⟨h.1, by
                rw [input.outerTree.treeShape_depth_eq tupleD' a_out]
                exact Nat.lt_succ_of_lt h.2⟩)) ∧
        (∀ i_out : Fin input.numeric.outer.params.degLeft,
          let e_out := ((input.outerTree.outEdges tupleD' a_out) i_out).1
          let b_out := (input.numeric.outer.instanceOf tupleD').evalGraph.graph.right e_out
          innerValueEquiv
            ((FunctionDomain.encodedToDecoded input.numeric.inner.sourceDomain
                (innerCodeword f tupleD' b_out)).1
              (input.numeric.inner.uniform.pointAssoc a_in)) =
            nodeVal ((input.outerTree.treeShape tupleD' a_out).nodeAt
              (input.outerTree.omegaToLeaf tupleD' a_out
                (input.outerTree.readerOmega tupleD'
                  ((input.numeric.outer.instanceOf tupleD').evalGraph.graph.label e_out)))
              ⟨(input.outerTree.treeShape tupleD' a_out).depth,
                Nat.lt_succ_self _⟩))
  /-- **Decoded-message transport law** for `innerMsgToOuterTarget`.  When an inner
  source decoded message `fin` is viewed as the outer-target assignment
  `innerMsgToOuterTarget fin`, evaluating at a target point is the same
  `𝔽`-value as evaluating `fin` at the corresponding inner-source point and
  transporting across `innerValueEquiv`.  The outer right-reader `eval` law and
  the target-to-source value transport are supplied by `input.outerTree`. -/
  innerMsgToOuterTarget_value :
    ∀ (fin : input.numeric.inner.sourceDomain.Decoded)
      (p : input.numeric.outer.targetDomain.Point),
      (innerMsgToOuterTarget fin).1 p =
        innerValueEquiv (fin.1 (innerSourceEquiv.symm p))
  /-- **Def 7.5 completion for the §16 greedy satisfaction step.**  A functional
  partial choice of decoded leaf messages that is compatible with one
  satisfiability-tree node assignment can be completed to an outer decoded left
  label satisfying `a_out`; on each selected leaf, its projection is exactly the
  selected decoded message transported to the outer target domain.

  This is the paper's step "Complete `σ_{a_out,i}` into an assignment ... such that
  `sat_Gout(a_out,σ)=true`".  The empty-selection case is the padding case. -/
  outerPartialCompletion :
    ∀ (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
          input.numeric.outer.sourceDomain.Point)
      (a_out : (input.numeric.outer.instanceOf tuple).evalGraph.graph.A)
      (Selected : input.outerTree.Omega → input.numeric.inner.sourceDomain.Decoded → Prop),
      (∀ xi_out f g, Selected xi_out f → Selected xi_out g → f = g) →
      ((∃ xi_out f, Selected xi_out f) →
        ∃ nodeVal : (input.outerTree.treeShape tuple a_out).Node →
            input.numeric.outer.targetDomain.Value,
          ∀ xi_out f, Selected xi_out f →
            ∀ h : Fin input.numeric.outer.params.depth,
              innerValueEquiv
                  (f.1 (innerSourceEquiv.symm
                    (input.outerTree.pointSpec tuple a_out
                      (input.outerTree.omegaToLeaf tuple a_out xi_out) h))) =
                nodeVal (section16TreeNodeAt input tuple a_out
                  (input.outerTree.omegaToLeaf tuple a_out xi_out) h)) →
      ∃ σ : (input.numeric.outer.instanceOf tuple).SigmaA.Decoded,
        (input.numeric.outer.instanceOf tuple).evalGraph.graph.sat a_out σ ∧
          ∀ ξ f, Selected (input.outerTree.readerOmega tuple ξ) f →
            (input.numeric.outer.instanceOf tuple).evalGraph.graph.proj a_out σ ξ =
              innerMsgToOuterTarget f
  /-- The edge-query slot really carries the corresponding outer tree ancestor
  point.  This is the formal version of paper step 2's statement that an edge
  `e_out=(a_out,b_out)` querying `P_{a_out,label(e_out)}(h)` contributes that
  point to the queried points of `b_out`. -/
  edgeQueriedPoint_spec :
    ∀ (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
          input.numeric.outer.sourceDomain.Point)
      (e_out : (input.numeric.outer.instanceOf tuple).evalGraph.graph.Edge)
      (h : Fin input.numeric.outer.params.depth),
      edgeQueriedPoint tuple
          ((input.numeric.outer.instanceOf tuple).evalGraph.graph.right e_out)
          (edgePathSlot tuple e_out h) =
        innerSourceEquiv.symm
          (input.outerTree.pointSpec tuple
            ((input.numeric.outer.instanceOf tuple).evalGraph.graph.left e_out)
            (input.outerTree.omegaToLeaf tuple
              ((input.numeric.outer.instanceOf tuple).evalGraph.graph.left e_out)
              (input.outerTree.readerOmega tuple
                ((input.numeric.outer.instanceOf tuple).evalGraph.graph.label e_out)))
            h)
  /-- **Composed value-carrier coherence (Def 7.5(4)).**  The composed reader's
  target/source `valueEquiv` (`targetValueEquiv`) factors as the inner RM-RPR's
  Def-7.5(4) value transport followed by `innerValueEquiv` and the outer reader's
  `valueEquiv` (`= composedValueEquiv` precomposed with the inner transport).
  It lets the composed Def-7.5(4) eval law read `σ` through the same `valueEquiv` that
  the composed reader uses (paper: all carriers are `𝔽`). -/
  targetValueEquiv_factors :
    ∀ (tupleIn : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
          input.numeric.inner.sourceDomain.Point)
      (x : input.numeric.inner.targetDomain.Value),
      targetValueEquiv x =
        input.outerTree.valueEquiv
          (innerValueEquiv (input.numeric.inner.targetEvalValueEquiv tupleIn x))
  /-- **Def 7.5(2) Labeling / Def 7.5(1) leaf labelling is onto**:
  the leaves of the OUTER satisfiability tree `T_{a_out}` ARE the outer reader labels
  `Ω_out` — every outer-tree leaf is `input.outerTree.omegaToLeaf` of some label.  The
  §16 composed forward direction uses it to cover the non-image extended leaves: an
  arbitrary extended leaf's outer prefix is `omegaToLeaf` of some outer label, so its
  prefix path-evaluations are pinned by the outer node-value table. -/
  outerOmegaToLeaf_surjective :
    ∀ (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
          input.numeric.outer.sourceDomain.Point)
      (a_out : (input.numeric.outer.instanceOf tuple).evalGraph.graph.A),
      Function.Surjective (input.outerTree.omegaToLeaf tuple a_out)

namespace Section16Geometry

/-- Build the Section-16 local geometry from the raw Lemma 16.1 input's
geometric realization data `input.numeric.geometry`. -/
def ofInput (input : Section16CompositionInput) : Section16Geometry input where
  innerSourceEquiv := input.numeric.geometry.innerSourceEquiv
  innerValueEquiv := input.numeric.geometry.innerValueEquiv
  targetValueEquiv := input.numeric.geometry.targetValueEquiv
  innerTargetPointNonempty := input.numeric.geometry.targetPointNonempty
  innerOmegaNonempty := input.numeric.geometry.omegaNonempty
  innerMsgToOuterTarget := input.numeric.geometry.innerMsgToOuterTarget
  edgeQueriedPoint := input.numeric.geometry.edgeQueriedPoint
  edgePathSlot := input.numeric.geometry.edgePathSlot
  innerEvalAtSlot := input.numeric.geometry.innerEvalAtSlot
  innerEvalAtSlot_eq := input.numeric.geometry.innerEvalAtSlot_eq
  innerCodeword := input.numeric.geometry.innerCodeword
  reading_consistency := input.numeric.geometry.reading_consistency
  satisfaction_consistency := input.numeric.geometry.satisfaction_consistency
  innerMsgToOuterTarget_value := input.numeric.geometry.innerMsgToOuterTarget_value
  outerPartialCompletion := input.numeric.geometry.outerPartialCompletion
  edgeQueriedPoint_spec := input.numeric.geometry.edgeQueriedPoint_spec
  targetValueEquiv_factors := input.numeric.geometry.targetValueEquiv_factors
  outerOmegaToLeaf_surjective := input.numeric.geometry.outerOmegaToLeaf_surjective

end Section16Geometry

/-- The concrete degenerate Lemma 16.1 input, viewed as a §16 composition input. -/
abbrev section16TrivialCompositionInput : Section16CompositionInput :=
  Section16CompositionInput.ofLemma161 lemma161TrivialCompositionInput

/--
The §16 geometry data for the concrete one-point Lemma 16.1 witness.

This shows that the full `Section16Geometry` interface is inhabited: all
decoded-message transport, queried-point, slot-evaluation, codeword, read
consistency, tree-satisfaction, completion, and queried-point specification
fields are realized by the degenerate RM-RR/RM-RPR readers.
-/
noncomputable def trivialSection16Geometry :
    Section16Geometry section16TrivialCompositionInput := by
  let : Subsingleton section16TrivialCompositionInput.numeric.inner.sourceDomain.Point := by
    change Subsingleton Unit
    infer_instance
  let : Subsingleton section16TrivialCompositionInput.numeric.inner.sourceDomain.Value := by
    change Subsingleton Unit
    infer_instance
  let : Subsingleton section16TrivialCompositionInput.numeric.outer.sourceDomain.Value := by
    change Subsingleton Unit
    infer_instance
  let : Subsingleton section16TrivialCompositionInput.numeric.outer.targetDomain.Value := by
    change Subsingleton Unit
    infer_instance
  have : Unique section16TrivialCompositionInput.numeric.inner.targetDomain.Value := by
    change Unique Unit
    infer_instance
  have : Unique section16TrivialCompositionInput.numeric.outer.sourceDomain.Value := by
    change Unique Unit
    infer_instance
  refine {
    innerSourceEquiv := Equiv.refl _
    innerValueEquiv := Equiv.refl _
    targetValueEquiv := Equiv.ofUnique _ _
    innerTargetPointNonempty := ?_
    innerOmegaNonempty := ?_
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
namespace Section16Geometry

variable {input : Section16CompositionInput}

/-- The uniform inner soundness constant comes from the inner RM-RPR construction algorithm,
not from §16-specific geometry. -/
abbrev innerSoundnessConstant (_geom : Section16Geometry input) : ℝ :=
  input.numeric.inner.soundnessConstant

/-- Nonnegativity of the construction-level inner soundness constant. -/
theorem innerSoundnessConstant_nonneg (geom : Section16Geometry input) :
    0 ≤ geom.innerSoundnessConstant :=
  input.numeric.inner.soundnessConstant_nonneg

/-- Every inner instance's soundness constant is bounded by the construction-level constant. -/
theorem inner_soundnessConstant_le (geom : Section16Geometry input)
    (tuple_in : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point) :
    (input.numeric.inner.instanceOf tuple_in).soundnessConstant ≤ geom.innerSoundnessConstant :=
  input.numeric.inner.output_soundnessConstant_le tuple_in

/-- Non-degeneracy: the inner source point space is nonempty, as part of the inner
RM-RPR construction algorithm. -/
theorem innerPointNonempty (_geom : Section16Geometry input) :
    Nonempty input.numeric.inner.sourceDomain.Point :=
  input.numeric.inner.sourcePointNonempty

/-- Non-degeneracy: the inner source decoded-message space is nonempty, as part of
the inner RM-RPR construction algorithm. -/
theorem innerSourceDecodedNonempty (_geom : Section16Geometry input) :
    Nonempty input.numeric.inner.sourceDomain.Decoded :=
  input.numeric.inner.sourceDecodedNonempty

/-- Non-degeneracy: the uniform inner right/evaluating carrier is nonempty, as part
of the inner RM-RPR construction algorithm. -/
theorem innerBNonempty (_geom : Section16Geometry input) :
    Nonempty input.numeric.inner.uniform.B :=
  input.numeric.inner.uniformBNonempty

/-- Non-degeneracy: every concrete inner left/query carrier is nonempty.  This
follows from the positive point-association multiplicity over any source point. -/
theorem innerANonempty (_geom : Section16Geometry input)
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point) :
    Nonempty (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.A := by
  classical
  obtain ⟨p⟩ := input.numeric.inner.sourcePointNonempty
  have hcard := input.numeric.inner.output_pointAssociation_regular tuple p
  have hpos :
      0 < Fintype.card {a : (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.A //
        (input.numeric.inner.instanceOf tuple).evalGraph.point a = p} := by
    rw [hcard]
    exact input.numeric.inner.pointAssociationMultiplicity_pos
  rcases Fintype.card_pos_iff.mp hpos with ⟨a⟩
  exact ⟨a.1⟩

/-- The plain-RM decoded source-code agreement bound used in the §16 projection step comes
from the inner RM-RPR construction algorithm, not from §16 geometry. -/
abbrev innerCodeRelativeDistance (_geom : Section16Geometry input) : ℝ :=
  input.numeric.inner.sourceCodeRelativeDistance

/-- Nonnegativity of the inner decoded source-code agreement bound. -/
theorem innerCodeRelativeDistance_nonneg (geom : Section16Geometry input) :
    0 ≤ geom.innerCodeRelativeDistance :=
  input.numeric.inner.sourceCodeRelativeDistance_nonneg

/-- The inner decoded source-code agreement bound is at most `d₁'/|F|`. -/
theorem innerCodeRelativeDistance_le (geom : Section16Geometry input) :
    geom.innerCodeRelativeDistance ≤
      (input.numeric.inner.source.decodingDegree : ℝ) /
        (input.numeric.inner.source.fieldCard : ℝ) :=
  input.numeric.inner.sourceCodeRelativeDistance_le

/-- Distinct inner decoded messages agree on at most the inner source-code bound. -/
theorem inner_code_relative_distance (geom : Section16Geometry input)
    (f g : input.numeric.inner.sourceDomain.Decoded) (hfg : f ≠ g) :
    Probability.eventProb (fun p : input.numeric.inner.sourceDomain.Point => f.1 p = g.1 p)
      ≤ geom.innerCodeRelativeDistance :=
  input.numeric.inner.source_code_relative_distance f g hfg

/-- The outer graph label type identified with the Def-7.5 reader leaf set
`Ω_out`, supplied by the outer RM-RR tree-reader data. -/
abbrev readerOmega (_geom : Section16Geometry input)
    (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point) :
    (input.numeric.outer.instanceOf tuple).evalGraph.graph.Omega → input.outerTree.Omega :=
  input.outerTree.readerOmega tuple

/-- The reader leaf-set element identified with the concrete leaf of the outer
satisfiability tree `T_a`, supplied by the outer RM-RR tree-reader data. -/
abbrev omegaToLeaf (_geom : Section16Geometry input)
    (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf tuple).evalGraph.graph.A) :
    input.outerTree.Omega → (input.outerTree.treeShape tuple a).Leaf :=
  input.outerTree.omegaToLeaf tuple a

/-- The `degleft_out` outgoing edges of `a_out`, enumerated by the outer RM-RR
reader data as required for the composed-label construction. -/
abbrev outEdges (_geom : Section16Geometry input)
    (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf tuple).evalGraph.graph.A) :
    Fin input.numeric.outer.params.degLeft ≃
      {e : (input.numeric.outer.instanceOf tuple).evalGraph.graph.Edge //
        (input.numeric.outer.instanceOf tuple).evalGraph.graph.left e = a} :=
  input.outerTree.outEdges tuple a

/-- The common number of outgoing outer edges carrying a fixed `ξ_out` label,
from the Def. 7.5 labeling law of the outer reader. -/
abbrev outLabelMultiplicity (_geom : Section16Geometry input) : ℕ :=
  input.outerTree.outLabelMultiplicity

/-- Label-balance of outgoing outer edges, used by the Prop. 16.4 halting
argument to pass from edge probability to a fraction of `ξ_out ∈ Ω_out`. -/
theorem outLabelFiber_card (geom : Section16Geometry input)
    (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf tuple).evalGraph.graph.A)
    (xi_out : input.outerTree.Omega) :
    Fintype.card
      {e_out : {e_out : (input.numeric.outer.instanceOf tuple).evalGraph.graph.Edge //
          (input.numeric.outer.instanceOf tuple).evalGraph.graph.left e_out = a_out} //
        geom.readerOmega tuple
          ((input.numeric.outer.instanceOf tuple).evalGraph.graph.label e_out.1) = xi_out}
      = geom.outLabelMultiplicity :=
  input.outerTree.outLabelFiber_card tuple a_out xi_out

/-- The composed source values and the inner source values are both the paper's
field `𝔽`.  In Lean this is the composite of the inner-source/outer-target
identification and the outer reader's target/source value identification. -/
abbrev composedValueEquiv (geom : Section16Geometry input) :
    input.numeric.inner.sourceDomain.Value ≃ input.numeric.outer.sourceDomain.Value :=
  geom.innerValueEquiv.trans input.outerTree.valueEquiv

/-- The `k` target-domain vertex-query points `p_1,…,p_k ∈ F^w` of each outer
right vertex, supplied by the Def. 7.5 tuple-evaluation law of the outer reader. -/
abbrev targetEvalPoints (_geom : Section16Geometry input)
    (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point) :
    (input.numeric.outer.instanceOf tuple).evalGraph.graph.B →
      Fin input.numeric.outer.tupleArity → input.numeric.outer.targetDomain.Point :=
  input.outerTree.targetEvalPoints tuple

/-- The Def. 7.5 tuple-evaluation law of the outer RM-RR reader, exposed through
the §16 geometry notation. -/
theorem outer_eval_targetEvalPoints (geom : Section16Geometry input)
    (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b : (input.numeric.outer.instanceOf tuple).evalGraph.graph.B)
    (σ : input.numeric.outer.targetDomain.Decoded)
    (j : Fin input.numeric.outer.tupleArity) :
    (input.numeric.outer.instanceOf tuple).evalGraph.eval b σ j =
      input.outerTree.valueEquiv (σ.1 (geom.targetEvalPoints tuple b j)) :=
  input.outerTree.eval_targetEvalPoints tuple b σ j

/-- The §16 read bridge's outer-evaluation identity, derived from the shared
Def. 7.5 tuple-evaluation law plus the pointwise decoded-message transport law. -/
theorem innerMsgToOuterTarget_eval (geom : Section16Geometry input)
    (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b_out : (input.numeric.outer.instanceOf tuple).evalGraph.graph.B)
    (fin : input.numeric.inner.sourceDomain.Decoded)
    (q : Fin input.numeric.outer.tupleArity) :
    (input.numeric.outer.instanceOf tuple).evalGraph.eval b_out
        (geom.innerMsgToOuterTarget fin) q =
      geom.composedValueEquiv
        (fin.1 (geom.innerSourceEquiv.symm
          (geom.targetEvalPoints tuple b_out q))) := by
  rw [geom.outer_eval_targetEvalPoints tuple b_out (geom.innerMsgToOuterTarget fin) q]
  rw [geom.innerMsgToOuterTarget_value fin (geom.targetEvalPoints tuple b_out q)]
  rfl

/-- The fixed inner uniform structure carried by the §16 inner RM-RPR
construction algorithm.  These accessors keep the geometry-facing notation
close to the paper while avoiding duplicate structure fields in
`Section16Geometry`. -/
abbrev innerUniform (_geom : Section16Geometry input) :
    RMRPRUniformStructure input.numeric.inner.sourceDomain input.numeric.inner.targetDomain
      input.numeric.inner.tupleArity input.numeric.inner.tupleCount
      input.numeric.inner.instanceOf :=
  input.numeric.inner.uniform

/-- The uniform inner left alphabet `Σ_{A_in}` from the inner algorithm. -/
abbrev innerSigmaA (geom : Section16Geometry input) : FunctionDomain :=
  geom.innerUniform.sigmaA

/-- The uniform inner left-vertex set `A_in` from the inner algorithm. -/
abbrev innerA (geom : Section16Geometry input) : Type :=
  geom.innerUniform.A

/-- `A_in` is finite. -/
abbrev innerAFintype (geom : Section16Geometry input) : Fintype geom.innerA :=
  geom.innerUniform.fintypeA

/-- The uniform inner right-vertex set `B_in` from the inner algorithm. -/
abbrev innerB (geom : Section16Geometry input) : Type :=
  geom.innerUniform.B

/-- `B_in` is finite. -/
abbrev innerBFintype (geom : Section16Geometry input) : Fintype geom.innerB :=
  geom.innerUniform.fintypeB

/-- `B_in` has decidable equality. -/
abbrev innerBDecEq (geom : Section16Geometry input) : DecidableEq geom.innerB :=
  geom.innerUniform.decEqB

/-- `A_in` has decidable equality. -/
abbrev innerADecEq (geom : Section16Geometry input) : DecidableEq geom.innerA :=
  geom.innerUniform.decEqA

/-- The uniform inner label set `Ω_in` from the inner algorithm. -/
abbrev innerOmega (geom : Section16Geometry input) : Type :=
  geom.innerUniform.Omega

/-- `Ω_in` is finite. -/
abbrev innerOmegaFintype (geom : Section16Geometry input) : Fintype geom.innerOmega :=
  geom.innerUniform.fintypeOmega

/-- `Ω_in` is finite (instance form). -/
instance innerOmegaFintypeInst (geom : Section16Geometry input) : Fintype geom.innerOmega :=
  geom.innerUniform.fintypeOmega

/-- `Ω_in` is nonempty (instance form: the branch witness for the §16 composed
tree's `Ω_in`-branched final level). -/
instance innerOmegaNonemptyInst (geom : Section16Geometry input) : Nonempty geom.innerOmega :=
  geom.innerOmegaNonempty

/-- Per-tuple identification of the inner instance's `A`-vertices with `A_in`. -/
abbrev innerAEquiv (geom : Section16Geometry input)
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point) :
    (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.A ≃ geom.innerA :=
  geom.innerUniform.aEquiv tuple

/-- The fixed inner point associator `pnt_in : A_in → D₁`. -/
abbrev innerPointAssoc (geom : Section16Geometry input) :
    geom.innerA → input.numeric.inner.sourceDomain.Point :=
  geom.innerUniform.pointAssoc

/-- Concrete inner point maps agree with the uniform point associator. -/
theorem innerPointAssoc_uniform (geom : Section16Geometry input)
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point)
    (a : (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.A) :
    (input.numeric.inner.instanceOf tuple).evalGraph.point a =
      geom.innerPointAssoc (geom.innerAEquiv tuple a) :=
  geom.innerUniform.pointAssoc_uniform tuple a

/-- Per-tuple identification of the inner instance's `B`-vertices with `B_in`. -/
abbrev innerBEquiv (geom : Section16Geometry input)
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point) :
    (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.B ≃ geom.innerB :=
  geom.innerUniform.bEquiv tuple

/-- Per-tuple identification of concrete left alphabets with `Σ_{A_in}`. -/
abbrev innerSigmaAEquiv (geom : Section16Geometry input)
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point) :
    (input.numeric.inner.instanceOf tuple).SigmaA.Decoded ≃ geom.innerSigmaA.Decoded :=
  geom.innerUniform.sigmaAEquiv tuple

/-- Per-tuple identification of the inner instance's label set with `Ω_in`. -/
abbrev innerLabelEquiv (geom : Section16Geometry input)
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point) :
    (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.Omega ≃ geom.innerOmega :=
  geom.innerUniform.labelEquiv tuple

/-- The fixed inner projection map. -/
abbrev innerProj (geom : Section16Geometry input) :
    geom.innerA → geom.innerSigmaA.Decoded → geom.innerOmega →
      input.numeric.inner.targetDomain.Decoded :=
  geom.innerUniform.proj

/-- Concrete inner projections agree with the fixed inner projection. -/
theorem innerProj_uniform (geom : Section16Geometry input)
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point)
    (a : (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.A)
    (σ : (input.numeric.inner.instanceOf tuple).SigmaA.Decoded)
    (ξ : (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.Omega) :
    (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.proj a σ ξ =
      geom.innerProj (geom.innerAEquiv tuple a) (geom.innerSigmaAEquiv tuple σ)
        (geom.innerLabelEquiv tuple ξ) :=
  geom.innerUniform.proj_uniform tuple a σ ξ

/-- The paper's uniform inner RM-RPR structure viewed through the §16 geometry
notation.  The data itself comes from `input.numeric.inner.uniform`, not from
additional geometry hypotheses. -/
def innerUniformData (geom : Section16Geometry input) : Section16InnerUniformData input where
  innerSigmaA := geom.innerSigmaA
  innerA := geom.innerA
  innerAFintype := geom.innerAFintype
  innerB := geom.innerB
  innerBFintype := geom.innerBFintype
  innerBDecEq := geom.innerBDecEq
  innerADecEq := geom.innerADecEq
  innerOmega := geom.innerOmega
  innerOmegaFintype := geom.innerOmegaFintype
  innerAEquiv := geom.innerAEquiv
  innerPointAssoc := geom.innerPointAssoc
  innerPointAssoc_uniform := geom.innerPointAssoc_uniform
  innerBEquiv := geom.innerBEquiv
  innerSigmaAEquiv := geom.innerSigmaAEquiv
  innerLabelEquiv := geom.innerLabelEquiv
  innerProj := geom.innerProj
  innerProj_uniform := geom.innerProj_uniform

/-- The §16 composed source domain is the outer source domain `D = 𝔽^m` (the construction
reduces `D ↦ D₂`).  There is no diamond split, unlike §18; the composed source domain is
`outer.sourceDomain` verbatim. -/
abbrev composedDomain (_geom : Section16Geometry input) : FunctionDomain :=
  input.numeric.outer.sourceDomain

end Section16Geometry

/--
The **queried-point slot layout** (paper step 2): the inner reader's
`k' = k + degright_out·depth_out` tuple positions split into two ordered blocks —

* `Fin k` — the `k` *vertex* queried points `p_1,…,p_k` of `b_out`;
* `Fin (degright_out · depth_out)` — the `degright_out·depth_out` *edge* queried
  points along the tree paths of edges into `b_out`.

This is the §16 analog of §18's `section18SlotEquiv`, but with **no** `+1`
random-point block (in §18 that is the Hadamard index point).  It depends
only on the arithmetic identity `inner_tupleArity_eq`. -/
def section16SlotEquiv (input : Section16CompositionInput) :
    Fin input.numeric.inner.tupleArity ≃
      (Fin input.numeric.outer.tupleArity ⊕
        Fin (input.numeric.outer.params.degRight * input.numeric.outer.params.depth)) :=
  (finCongr input.numeric.inner_tupleArity_eq).trans
    (finSumFinEquiv (m := input.numeric.outer.tupleArity)
      (n := input.numeric.outer.params.degRight * input.numeric.outer.params.depth)).symm

namespace Section16Geometry

variable {input : Section16CompositionInput}

/-- The outer `𝔽^m` tuple induced by a composed `D`-tuple: the §16 composed source
domain is `outer.sourceDomain` itself, so the outer tuple is the composed tuple
verbatim (no `⟨x,y⟩` projection, unlike §18). -/
def outerTuple (_geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point) :
    Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point :=
  tupleD

end Section16Geometry

/--
**The queried points of `b_out`** (paper step 2): the inner
algorithm `A_in` is invoked on the `k' = k + degright_out·depth_out` queried
points of `b_out`.  For a slot `j` decomposed by `section16SlotEquiv`:

* **vertex** slot `q` — the `q`-th target eval point `p_q ∈ 𝔽^w` of `b_out`
  (carried into the inner source point space across `innerSourceEquiv`);
* **edge** slot — an edge queried point along a tree path; here taken to be the
  ancestor point of the matching leaf (the geometric placement is supplied by the
  outer tree data through `edgeQueriedPoint`, with `edgeQueriedPoint_spec`
  identifying the paper's path point for each incoming outer edge).

Since the inner is keyed by `b_out` (it reads `b_out`'s queried points), this is
parameterized by `b_out`, unlike §18's `⟨a_out, ξ_out⟩` keying.
There is a single inner tuple (`inner.tupleCount = 1`). -/
def section16QueriedPoints (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b_out : (input.numeric.outer.instanceOf
      (geom.outerTuple tupleD)).evalGraph.graph.B) :
    Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point :=
  fun _ j =>
    let tupleOut := geom.outerTuple tupleD
    match section16SlotEquiv input j with
    | Sum.inl q =>
        -- vertex queried point p_q ∈ 𝔽^w of b_out
        geom.innerSourceEquiv.symm (geom.targetEvalPoints tupleOut b_out q)
    | Sum.inr e =>
        -- edge queried point ⟨degright × depth⟩: the ancestor point along the
        -- tree path supplied by the geometry's `edgeQueriedPoint` placement
        geom.edgeQueriedPoint tupleOut b_out e

/--
**The inner instance `G_in^{b_out}` at an outer right vertex** (paper step 3): invoke the inner
RM-RPR algorithm `A_in` on the queried points of `b_out`.  Keyed by `b_out` directly. -/
def section16InnerInstanceAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b_out : (input.numeric.outer.instanceOf
      (geom.outerTuple tupleD)).evalGraph.graph.B) :
    RightPointReaderLDRC input.numeric.inner.sourceDomain input.numeric.inner.targetDomain
      input.numeric.inner.tupleArity input.numeric.inner.tupleCount
      (section16QueriedPoints input geom tupleD b_out) :=
  input.numeric.inner.instanceOf _

/--
**The inner instance `G_in^{b_out}` for an outer edge** (paper step 3): the
instance at `b_out = right e_out`, whose edge set `E_in^{b_out}` is the inner
factor of the composed graph's dependent edge type. -/
def section16InnerInstance (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge) :
    RightPointReaderLDRC input.numeric.inner.sourceDomain input.numeric.inner.targetDomain
      input.numeric.inner.tupleArity input.numeric.inner.tupleCount
      (section16QueriedPoints input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)) :=
  section16InnerInstanceAt input geom tupleD
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)

/-- The inner decoded constraint graph attached to a fixed outer edge. -/
abbrev section16InnerGraph (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge) :=
  (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph

/-- The inner edge carrier attached to a fixed outer edge. -/
abbrev section16InnerEdge (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge) :
    Type :=
  (section16InnerGraph input geom tupleD e_out).Edge

/-- The index of an outer edge among the edges leaving its left endpoint
(paper step 5, `e_out = e_{G_out}(a_out,i)`). -/
def section16OuterEdgeIndex (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge) :
    Fin input.numeric.outer.params.degLeft :=
  (geom.outEdges (geom.outerTuple tupleD)
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)).symm
    ⟨e_out, rfl⟩

/-- Roundtrip of the outgoing-edge enumeration: the index of the `i`-th outgoing
edge of `a_out` is `i`.  This is the inverse direction of the `outEdges`/`label`
roundtrip used in the §16 satisfaction lemmas. -/
theorem section16_outerEdgeIndex_outEdges (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (i : Fin input.numeric.outer.params.degLeft) :
    section16OuterEdgeIndex input geom tupleD ((geom.outEdges (geom.outerTuple tupleD) a_out) i).1
      = i := by
  set e0 := ((geom.outEdges (geom.outerTuple tupleD) a_out) i).1 with he0def
  have he0 :
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e0 = a_out :=
    ((geom.outEdges (geom.outerTuple tupleD) a_out) i).2
  -- `section16OuterEdgeIndex e0` is `(outEdges (left e0)).symm ⟨e0, rfl⟩`; transport its index
  -- `left e0` to `a_out` along `he0`.
  unfold section16OuterEdgeIndex
  have hkey :
      (geom.outEdges (geom.outerTuple tupleD) a_out).symm ⟨e0, he0⟩ = i := by
    rw [Equiv.symm_apply_eq]
  refine Eq.trans ?_ hkey
  -- The `(left e0)`-keyed symm and the `a_out`-keyed symm of `⟨e0, ·⟩` agree under `he0`.
  clear_value e0
  cases he0
  rfl

/-- **Outer label-fiber factor is `1`** (paper step 5).  For a fixed outer left
vertex `a_out` and a fixed outgoing-edge index `i`, exactly one outer edge leaves
`a_out` with index `i`: the pair `(left e_out = a_out, section16OuterEdgeIndex
e_out = i)` pins `e_out` uniquely, because `section16OuterEdgeIndex` restricted to
the edges leaving `a_out` is `(geom.outEdges a_out).symm`, a bijection.  This is
the outer factor `1` of the composed label multiplicity (not
`outerTree.outLabelMultiplicity`).  The remaining inner per-label fiber count is a §13
expander-regularity fact (`section16InnerLabelFiberCard_eq`). -/
theorem section16_outerEdgeIndexFiber_card (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (i : Fin input.numeric.outer.params.degLeft) :
    Fintype.card
      {e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge //
        (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out = a_out ∧
          section16OuterEdgeIndex input geom tupleD e_out = i} = 1 := by
  classical
  -- The unique witness is the `i`-th outgoing edge of `a_out`.
  let e0 := ((geom.outEdges (geom.outerTuple tupleD) a_out) i).1
  have he0_left :
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e0 = a_out :=
    ((geom.outEdges (geom.outerTuple tupleD) a_out) i).2
  refine Fintype.card_eq_one_iff.mpr ⟨⟨e0, he0_left, ?_⟩, ?_⟩
  · -- `outerEdgeIndex e0 = i`: roundtrip of the `outEdges` equiv.
    exact section16_outerEdgeIndex_outEdges input geom tupleD a_out i
  · -- Uniqueness: any edge with `left = a_out` and `outerEdgeIndex = i` equals `e0`.
    rintro ⟨e, hleft, hidx⟩
    apply Subtype.ext
    -- From `outerEdgeIndex e = i` and `left e = a_out`, recover `e` via the equiv.
    have hfwd :
        (geom.outEdges (geom.outerTuple tupleD) a_out)
            ((geom.outEdges (geom.outerTuple tupleD) a_out).symm ⟨e, hleft⟩) = ⟨e, hleft⟩ :=
      Equiv.apply_symm_apply _ _
    have hsymm :
        (geom.outEdges (geom.outerTuple tupleD) a_out).symm ⟨e, hleft⟩ = i := by
      have : section16OuterEdgeIndex input geom tupleD e = i := hidx
      unfold section16OuterEdgeIndex at this
      -- The ambient `left e` is propositionally `a_out` (`hleft`); transport.
      subst hleft
      exact this
    have : (geom.outEdges (geom.outerTuple tupleD) a_out) i = ⟨e, hleft⟩ := by
      rw [← hsymm]; exact hfwd
    simpa [e0] using congrArg Subtype.val this.symm

/--
The composed left alphabet `Σ_A = [degleft_out] → Σ_{A_in},dec` as a
`FunctionDomain` (paper step 6): a left label assigns, to each
outgoing-edge index `i`, a decoded inner left-alphabet symbol.  Since
`Σ_{A_in}` is itself a function-space over `Ω_in`, this represents the paper's
`Ω = [degleft_out] × Ω_in`, with block length `degleft_out · block_in`. -/
def section16ComposedSigmaA (input : Section16CompositionInput)
    (geom : Section16Geometry input) : FunctionDomain :=
  @FunctionDomain.functionSpace (Fin input.numeric.outer.params.degLeft) inferInstance
    inferInstance geom.innerSigmaA

/--
Restriction of a composed left label `σ_a ∈ Σ_{A,dec} =
([degleft_out] → Σ_{A_in,dec})` to its component at an outgoing-edge index `i`
(paper `σ_a(⟨i, ξ_in⟩)`). -/
def section16RestrictSigmaA (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (sigmaA : (section16ComposedSigmaA input geom).Decoded)
    (i_out : Fin input.numeric.outer.params.degLeft) :
    geom.innerSigmaA.Decoded :=
  ⟨fun p => sigmaA.1 (i_out, p), sigmaA.2 i_out⟩

/-- The inner instance's decoded left alphabet recovered from a uniform-`Σ_{A_in}`
symbol, at the inner instance for `b_out` (transport across the geometry's
per-instance `innerSigmaAEquiv`). -/
def section16InnerSigmaAAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (s : geom.innerSigmaA.Decoded) :
    (section16InnerInstanceAt input geom tupleD b_out).SigmaA.Decoded :=
  (geom.innerSigmaAEquiv (section16QueriedPoints input geom tupleD b_out)).symm s

/-- The concrete inner satisfaction predicate of `G_in^{b_out}` transported to
the uniform inner `A_in` and `Σ_{A_in}` carriers.  Unlike projection, this is not
part of the paper's uniform point-association structure; it is read from the concrete
inner instance selected by `b_out`. -/
def section16InnerSatAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (a : geom.innerA) (s : geom.innerSigmaA.Decoded) : Prop :=
  let tupleIn := section16QueriedPoints input geom tupleD b_out
  let aConcrete := (geom.innerAEquiv tupleIn).symm a
  (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.sat
    aConcrete (section16InnerSigmaAAt input geom tupleD b_out s)

/-- The inner satisfiability tree of `G_in^{b_out}` attached to the concrete inner
left vertex `(innerAEquiv …).symm a`, supplied by the inner Def-7.5(1) tree-reader
data (`input.innerTree`).  Depth-1 (paper Def 7.6(1) → Def 7.5(1)). -/
def section16InnerTreeShapeAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (a : geom.innerA) : RegularTreeShape :=
  input.innerTree.treeShape (section16QueriedPoints input geom tupleD b_out)
    ((geom.innerAEquiv (section16QueriedPoints input geom tupleD b_out)).symm a)

/-- The inner Def-7.5(1) per-leaf value table of `G_in^{b_out}` at the concrete
inner left vertex, supplied by `input.innerTree`.  A single inner field VALUE per
(inner leaf, depth) — the paper's value-consistency carrier. -/
def section16InnerLeafEvalAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (a : geom.innerA) (s : geom.innerSigmaA.Decoded) :
    (section16InnerTreeShapeAt input geom tupleD b_out a).Leaf →
      Fin (section16InnerTreeShapeAt input geom tupleD b_out a).depth →
      input.numeric.inner.targetDomain.Value :=
  input.innerTree.leafEvalOf (section16QueriedPoints input geom tupleD b_out)
    ((geom.innerAEquiv (section16QueriedPoints input geom tupleD b_out)).symm a)
    (section16InnerSigmaAAt input geom tupleD b_out s)

/-- **Inner Def-7.5(1) satisfaction law transported to §16** (paper Def 7.6(1) →
Def 7.5(1)).  The §16 inner-sat predicate `section16InnerSatAt` is exactly tree-consistency
of the inner value table `section16InnerLeafEvalAt` over the inner satisfiability tree, by the
field `input.innerTree.sat_treeSat_iff` of the inner RM-RPR.  Since the inner per-label
"opinion" is a single field value, the §16 composed tree's final `Ω_in`-branched level can
encode the inner sat. -/
theorem section16InnerSatAt_treeConsistent_iff (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (a : geom.innerA) (s : geom.innerSigmaA.Decoded) :
    section16InnerSatAt input geom tupleD b_out a s ↔
      TreeConsistent (section16InnerTreeShapeAt input geom tupleD b_out a)
        (section16InnerLeafEvalAt input geom tupleD b_out a s) :=
  input.innerTree.sat_treeSat_iff (section16QueriedPoints input geom tupleD b_out)
    ((geom.innerAEquiv (section16QueriedPoints input geom tupleD b_out)).symm a)
    (section16InnerSigmaAAt input geom tupleD b_out s)

/-- The inner tuple slot of an edge-path queried point (paper step 8,
`0 ≤ h ≤ depth_out - 1`): the edge-query block of `section16SlotEquiv`. -/
def section16EdgeSlot (input : Section16CompositionInput)
    (r : Fin (input.numeric.outer.params.degRight * input.numeric.outer.params.depth)) :
    Fin input.numeric.inner.tupleArity :=
  (section16SlotEquiv input).symm (Sum.inr r)

/-- The composed graph's dependent edge type (paper step 4): an outer edge `e_out`
paired with an inner edge of its inner instance `G_in^{right e_out}`.  A
`reducible` abbreviation so `eval`/`tupleIndex` can destructure `⟨e_out, e_in⟩`. -/
abbrev section16ComposedEdge (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point) : Type :=
  Σ e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge,
    (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge

/-- The outer-tree leaf selected by the outer edge in outgoing slot `i_out`. -/
def section16OuterLeafAtIndex (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (i_out : Fin input.numeric.outer.params.degLeft) :
    (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).Leaf :=
  let e_out := ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1
  geom.omegaToLeaf (geom.outerTuple tupleD) a_out
    (geom.readerOmega (geom.outerTuple tupleD)
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out))

/-- The value of the composed leaf assignment at an outer path queried point
`P_{a_out,label(e_out)}(h)`, transported to the outer-target value carrier.
This is paper step 8's `Q_ξ(P_{a,ξ}(h))` in the `h < depth_out` case. -/
def section16ComposedPathEval (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (sigmaA : (section16ComposedSigmaA input geom).Decoded)
    (i_out : Fin input.numeric.outer.params.degLeft)
    (xi_in : geom.innerOmega)
    (h : Fin input.numeric.outer.params.depth) :
    input.numeric.outer.targetDomain.Value :=
  let e_out := ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1
  let b_out := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
  let tupleIn := section16QueriedPoints input geom tupleD b_out
  geom.innerValueEquiv
    (geom.innerEvalAtSlot tupleIn
      (geom.innerProj a.2 (section16RestrictSigmaA input geom sigmaA i_out) xi_in)
      (section16EdgeSlot input (geom.edgePathSlot (geom.outerTuple tupleD) e_out h)))

/-- The value at the depth-`depth_out` leaf node `ξ_out`, namely the inner
RM-RPR point evaluation of the component assigned to outgoing slot `i_out`
(paper step 8, `h = depth_out`). -/
def section16ComposedLeafPointEval (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (sigmaA : (section16ComposedSigmaA input geom).Decoded)
    (i_out : Fin input.numeric.outer.params.degLeft) :
    input.numeric.outer.targetDomain.Value :=
  let e_out := ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1
  let b_out := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
  let tupleIn := section16QueriedPoints input geom tupleD b_out
  let a_in := (geom.innerAEquiv tupleIn).symm a.2
  geom.innerValueEquiv
    ((section16InnerInstanceAt input geom tupleD b_out).evalGraph.evalPoint a_in
      (section16InnerSigmaAAt input geom tupleD b_out
        (section16RestrictSigmaA input geom sigmaA i_out)))

/-- The full §16 composed tree-SAT predicate (paper step 8).
It contains the inner-sat checks for every outgoing edge index and the
pointwise outer-tree consistency table over the copied outer satisfiability
tree, including the depth-`depth_out` leaf value supplied by the inner
point-evaluation function.  The inner checks use the concrete inner instance
`G_in^{b_out}` selected by the outgoing outer edge, as in the paper. -/
def section16ComposedSat (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (sigmaA : (section16ComposedSigmaA input geom).Decoded) : Prop :=
  (∀ i_out : Fin input.numeric.outer.params.degLeft,
    let e_out := ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1
    let b_out := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
    section16InnerSatAt input geom tupleD b_out a.2
      (section16RestrictSigmaA input geom sigmaA i_out)) ∧
  ∃ nodeVal : (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).Node →
      input.numeric.outer.targetDomain.Value,
    (∀ (i_out : Fin input.numeric.outer.params.degLeft) (xi_in : geom.innerOmega)
        (h : Fin input.numeric.outer.params.depth),
      section16ComposedPathEval input geom tupleD a sigmaA i_out xi_in h =
        nodeVal ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).nodeAt
          (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
          ⟨h.1, by
            rw [input.outerTree.treeShape_depth_eq (geom.outerTuple tupleD) a.1]
            exact Nat.lt_succ_of_lt h.2⟩)) ∧
    (∀ i_out : Fin input.numeric.outer.params.degLeft,
      section16ComposedLeafPointEval input geom tupleD a sigmaA i_out =
        nodeVal ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).nodeAt
          (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
          ⟨(input.outerTree.treeShape (geom.outerTuple tupleD) a.1).depth,
            Nat.lt_succ_self _⟩))

/--
**The composed projection constraint graph** (paper steps 4–8).

* `A = A_out × A_in`, `B = B_out × B_in` (step 4);
* `Edge = Σ e_out, E_in^{right e_out}` — the dependent product of an outer edge
  with an inner edge of `G_in^{right e_out}` (step 4);
* `Omega = [degleft_out] × Ω_in`, `label e = ⟨i, ξ_in⟩` (step 5);
* `proj(⟨a_out,a_in⟩, σ_a, ⟨i,ξ_in⟩) = proj_{G_in^{b_out}}(a_in, σ_a(i),
  ξ_in)` (step 6, the inner projection of the restricted left label);
* `sat(⟨a_out,a_in⟩, σ_a)` — the full **tree-SAT** constraint
  `section16ComposedSat` (step 8): every outgoing-index
  restriction satisfies the relevant inner RM-RPR constraints, and one
  outer-tree node-value table makes all outer path queried evaluations and
  depth-`depth_out` inner point-evaluations consistent.

The composed right alphabet (Target) is `D₂ = inner.targetDomain`.  This is the
§16 analog of `section18ComposedGraph`, stitching the per-`b_out` inner RM-RPR
instances (NOT per-`⟨a_out,ξ_out⟩` LR instances) — and with no `𝕃`-Hadamard
random-point slot. -/
def section16ComposedGraph (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point) :
    ComposableConstraintGraph (section16ComposedSigmaA input geom)
      input.numeric.inner.targetDomain :=
  let tupleOut := geom.outerTuple tupleD
  let Gout := (input.numeric.outer.instanceOf tupleOut).evalGraph
  { A := Gout.graph.A × geom.innerA
    B := Gout.graph.B × geom.innerB
    Edge := section16ComposedEdge input geom tupleD
    Omega := Fin input.numeric.outer.params.degLeft × geom.innerOmega
    fintypeA := by letI := geom.innerAFintype; infer_instance
    fintypeB := by letI := geom.innerBFintype; infer_instance
    fintypeEdge := by
      classical
      letI := Gout.graph.fintypeEdge
      letI : ∀ e_out : Gout.graph.Edge,
          Fintype (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge :=
        fun e_out =>
          (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
      infer_instance
    fintypeOmega := by
      letI := geom.innerOmegaFintype
      infer_instance
    decEqA := by letI := geom.innerADecEq; infer_instance
    decEqB := by letI := geom.innerBDecEq; infer_instance
    left := fun e =>
      ⟨Gout.graph.left e.1,
        geom.innerAEquiv (section16QueriedPoints input geom tupleD (Gout.graph.right e.1))
          ((section16InnerInstance input geom tupleD e.1).evalGraph.base.graph.left e.2)⟩
    right := fun e =>
      ⟨Gout.graph.right e.1,
        geom.innerBEquiv (section16QueriedPoints input geom tupleD (Gout.graph.right e.1))
          ((section16InnerInstance input geom tupleD e.1).evalGraph.base.graph.right e.2)⟩
    sat := section16ComposedSat input geom tupleD
    label := fun e =>
      ⟨section16OuterEdgeIndex input geom tupleD e.1,
        geom.innerLabelEquiv (section16QueriedPoints input geom tupleD (Gout.graph.right e.1))
          ((section16InnerInstance input geom tupleD e.1).evalGraph.base.graph.label e.2)⟩
    proj := fun a sigmaA xi =>
      -- Def 7.5 projection (paper step 6): restrict the function-space
      -- left label to its `ξ_out`-component and apply the uniform inner projection
      -- at the inner label `ξ_in`.
      geom.innerProj a.2 (section16RestrictSigmaA input geom sigmaA xi.1) xi.2 }

/-- The inner left assignment induced by a composed left assignment on the fiber
over an outer edge `e_out`.  If `e_out` has label `ξ_out`, the
inner label of `a_in` is the `ξ_out`-component of the composed label at
`(left e_out, a_in)`, transported through the uniform inner-structure
equivalence. -/
def section16InducedInnerCA (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded) :
    (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.A →
      (section16InnerInstance input geom tupleD e_out).SigmaA.Decoded :=
  fun a_in =>
    (geom.innerSigmaAEquiv
      (section16QueriedPoints input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))).symm
      (section16RestrictSigmaA input geom
        (CA ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out,
          geom.innerAEquiv
            (section16QueriedPoints input geom tupleD
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
            a_in))
        (section16OuterEdgeIndex input geom tupleD e_out))

/-- The inner tuple slot of the `q`-th vertex queried point (paper step 7): the `q`-cell of the
vertex block of `section16SlotEquiv`.  The composed evaluation reads the inner evaluation at these
`k` slots. -/
def section16VertexSlot (input : Section16CompositionInput)
    (q : Fin input.numeric.outer.tupleArity) : Fin input.numeric.inner.tupleArity :=
  (section16SlotEquiv input).symm (Sum.inl q)

/--
**The composed evaluation** (paper step 7): `eval_G(b, σ_b)` is the
inner evaluation `eval_{G_in^{b_out}}(b_in, σ_b)` truncated to the `k` positions
of the vertex queried points of `b_out`.  The value is carried across
`composedValueEquiv` (both inner and composed source values are `𝔽`).  The inner
`B`-vertex is recovered from `b.2 : B_in` via the per-instance `innerBEquiv`. -/
def section16ComposedEval (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b : (section16ComposedGraph input geom tupleD).B)
    (sigmaB : input.numeric.inner.targetDomain.Decoded)
    (q : Fin input.numeric.outer.tupleArity) : geom.composedDomain.Value :=
  let b_in :=
    (geom.innerBEquiv (section16QueriedPoints input geom tupleD b.1)).symm b.2
  geom.composedValueEquiv
    ((section16InnerInstanceAt input geom tupleD b.1).evalGraph.base.eval b_in sigmaB
      (section16VertexSlot input q))

/--
**The composed tuple index** (paper step 7): the right vertex `b =
⟨b_out, b_in⟩` is associated with the tuple `i` of its outer right endpoint
`b_out` — `tup_G(b) = tup_{G_out}(b_out)`. -/
def section16ComposedTupleIndex (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b : (section16ComposedGraph input geom tupleD).B) : Fin input.numeric.outer.tupleCount :=
  (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.tupleIndex b.1

/-! ### Composed quality (`δ_min`, `l_max`) -/

/-- The list-bound transformed argument `(1/(2b₁²))·δ^(2b₂+3)` of `lemma161ListMax`
is positive for `0 < δ` and `1 ≤ b₁`. -/
theorem lemma161ListMax_arg_pos {b₁ b₂ δ : ℝ} (hb₁ : 1 ≤ b₁) (hδ0 : 0 < δ) :
    0 < (1 / (2 * b₁ ^ (2 : ℕ))) * Real.rpow δ (2 * b₂ + 3) := by
  have hb₁0 : 0 < b₁ := lt_of_lt_of_le one_pos hb₁
  have h1 : 0 < 1 / (2 * b₁ ^ (2 : ℕ)) := by positivity
  exact mul_pos h1 (Real.rpow_pos_of_pos hδ0 _)

/-- The list-bound transformed argument `(1/(2b₁²))·δ^(2b₂+3)` of `lemma161ListMax`
is `< 1` for `0 < δ < 1`, `1 ≤ b₁` and `1 ≤ b₂`: `1/(2b₁²) ≤ 1/2` and
`δ^(2b₂+3) < 1` (positive exponent on a base `< 1`). -/
theorem lemma161ListMax_arg_lt_one {b₁ b₂ δ : ℝ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / (2 * b₁ ^ (2 : ℕ))) * Real.rpow δ (2 * b₂ + 3) < 1 := by
  have hb₁0 : 0 < b₁ := lt_of_lt_of_le one_pos hb₁
  have hpref : 1 / (2 * b₁ ^ (2 : ℕ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [hb₁, sq_nonneg b₁]
  have hrpow : Real.rpow δ (2 * b₂ + 3) < 1 :=
    Real.rpow_lt_one (le_of_lt hδ0) hδ1 (by linarith)
  have hrpow0 : 0 < Real.rpow δ (2 * b₂ + 3) := Real.rpow_pos_of_pos hδ0 _
  have hpref0 : 0 < 1 / (2 * b₁ ^ (2 : ℕ)) := by positivity
  calc (1 / (2 * b₁ ^ (2 : ℕ))) * Real.rpow δ (2 * b₂ + 3)
      ≤ (1 / 2) * Real.rpow δ (2 * b₂ + 3) :=
        mul_le_mul_of_nonneg_right hpref (le_of_lt hrpow0)
    _ < (1 / 2) * 1 := by
        apply mul_lt_mul_of_pos_left hrpow (by norm_num)
    _ = 1 / 2 := by ring
    _ < 1 := by norm_num

/-- `lemma161ListMax` is positive on `0 < δ < 1` for `1 ≤ b₁`, `1 ≤ b₂`, given an
outer list-bound profile that is positive on `(0,1)`: the prefactor `b₁/δ^b₂ > 0`,
and the outer profile is positive at the transformed argument (which lies in
`(0,1)` by the argument bounds). -/
theorem lemma161ListMax_pos {b₁ b₂ : ℝ} (lOut : ListBoundProfile)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < lemma161ListMax b₁ b₂ lOut.bound δ := by
  unfold lemma161ListMax
  have hb₁0 : 0 < b₁ := lt_of_lt_of_le one_pos hb₁
  have hpref : 0 < b₁ / Real.rpow δ b₂ := div_pos hb₁0 (Real.rpow_pos_of_pos hδ0 _)
  have hout : 0 < lOut.bound ((1 / (2 * b₁ ^ (2 : ℕ))) * Real.rpow δ (2 * b₂ + 3)) :=
    lOut.positive _ (lemma161ListMax_arg_pos hb₁ hδ0)
      (lemma161ListMax_arg_lt_one hb₁ hb₂ hδ0 hδ1)
  exact mul_pos hpref hout

/-- `lemma161ListMax` is weakly decreasing in `δ` on `(0,1)` for `1 ≤ b₁`,
`1 ≤ b₂`, given a decreasing positive outer profile.  Both factors decrease as `δ`
grows: the prefactor `b₁/δ^b₂` (the denominator `δ^b₂` grows) and
`lOut(transformed)` (the transformed argument grows, and `lOut` is decreasing). -/
theorem lemma161ListMax_decreasing {b₁ b₂ : ℝ} (lOut : ListBoundProfile)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1) :
    lemma161ListMax b₁ b₂ lOut.bound δ₂ ≤ lemma161ListMax b₁ b₂ lOut.bound δ₁ := by
  unfold lemma161ListMax
  have hb₁0 : 0 < b₁ := lt_of_lt_of_le one_pos hb₁
  have hb₂0 : 0 < b₂ := lt_of_lt_of_le one_pos hb₂
  have hδ₂0 : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
  -- prefactor decreasing: b₁/δ₂^b₂ ≤ b₁/δ₁^b₂
  have hrpow_le : Real.rpow δ₁ b₂ ≤ Real.rpow δ₂ b₂ :=
    Real.rpow_le_rpow (le_of_lt hδ₁) hle (le_of_lt hb₂0)
  have hr₁0 : 0 < Real.rpow δ₁ b₂ := Real.rpow_pos_of_pos hδ₁ _
  have hr₂0 : 0 < Real.rpow δ₂ b₂ := Real.rpow_pos_of_pos hδ₂0 _
  have hpref_le : b₁ / Real.rpow δ₂ b₂ ≤ b₁ / Real.rpow δ₁ b₂ :=
    div_le_div_of_nonneg_left (le_of_lt hb₁0) hr₁0 hrpow_le
  -- transformed argument increasing: arg(δ₁) ≤ arg(δ₂)
  have harg_le : (1 / (2 * b₁ ^ (2 : ℕ))) * Real.rpow δ₁ (2 * b₂ + 3)
      ≤ (1 / (2 * b₁ ^ (2 : ℕ))) * Real.rpow δ₂ (2 * b₂ + 3) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow (le_of_lt hδ₁) hle (by linarith)
  have harg₁0 : 0 < (1 / (2 * b₁ ^ (2 : ℕ))) * Real.rpow δ₁ (2 * b₂ + 3) :=
    lemma161ListMax_arg_pos hb₁ hδ₁
  have harg₂1 : (1 / (2 * b₁ ^ (2 : ℕ))) * Real.rpow δ₂ (2 * b₂ + 3) < 1 :=
    lemma161ListMax_arg_lt_one hb₁ hb₂ hδ₂0 hδ₂
  have hout_le : lOut.bound ((1 / (2 * b₁ ^ (2 : ℕ))) * Real.rpow δ₂ (2 * b₂ + 3))
      ≤ lOut.bound ((1 / (2 * b₁ ^ (2 : ℕ))) * Real.rpow δ₁ (2 * b₂ + 3)) :=
    lOut.decreasing harg₁0 harg_le harg₂1
  have hout₂0 : 0 ≤ lOut.bound ((1 / (2 * b₁ ^ (2 : ℕ))) * Real.rpow δ₂ (2 * b₂ + 3)) :=
    le_of_lt (lOut.positive _ (lemma161ListMax_arg_pos hb₁ hδ₂0) harg₂1)
  have hpref₁0 : 0 ≤ b₁ / Real.rpow δ₁ b₂ := le_of_lt (div_pos hb₁0 hr₁0)
  exact mul_le_mul hpref_le hout_le hout₂0 hpref₁0

/-- The composed list-size profile, `bound δ = lemma161ListMax b₁ b₂ l_max,out δ`.
Positivity/decreasing follow from the dedicated argument bounds and the outer profile's own
positivity/monotonicity. -/
def section16ComposedListMax (input : Section16CompositionInput) : ListBoundProfile where
  bound := fun δ =>
    lemma161ListMax input.numeric.b₁ input.numeric.b₂
      input.numeric.outer.quality.listMax.bound δ
  positive := fun _δ hδ0 hδ1 =>
    lemma161ListMax_pos input.numeric.outer.quality.listMax
      input.numeric.b₁_ge_one input.numeric.b₂_ge_one hδ0 hδ1
  decreasing := fun hδ₁ hle hδ₂ =>
    lemma161ListMax_decreasing input.numeric.outer.quality.listMax
      input.numeric.b₁_ge_one input.numeric.b₂_ge_one hδ₁ hle hδ₂

/-- `lemma161DeltaMin` is positive: it is the `max3` of the inner `δ_min,in > 0`
with two `rpow` terms (each `≥ 0`), hence `≥ δ_min,in > 0`. -/
theorem lemma161DeltaMin_pos {b₁ b₂ δMinOut δMinIn : ℝ} (d₁' fieldCard : ℕ)
    (hδMinIn : 0 < δMinIn) :
    0 < lemma161DeltaMin b₁ b₂ δMinOut δMinIn d₁' fieldCard := by
  unfold lemma161DeltaMin max3
  exact lt_of_lt_of_le hδMinIn (le_max_left _ _)

/-- The composed quality: `δ_min` set verbatim to `lemma161DeltaMin …` (so the
output's `deltaMin_eq` is `rfl`), and the list-size profile above (so `listMax_eq`
is `rfl`). -/
def section16ComposedQuality (input : Section16CompositionInput) : LDRCQuality where
  deltaMin :=
    lemma161DeltaMin input.numeric.b₁ input.numeric.b₂ input.numeric.outer.quality.deltaMin
      input.numeric.inner.quality.deltaMin input.numeric.outer.target.decodingDegree
      input.numeric.outer.target.fieldCard
  listMax := section16ComposedListMax input
  deltaMin_pos :=
    lemma161DeltaMin_pos _ _ input.numeric.inner.quality.deltaMin_pos
  deltaMin_lt_one := input.numeric.composed_deltaMin_lt_one

/-- The uniform inner left-vertex carrier is nonempty.  The geometry stores
nonemptiness for every concrete inner instance; transport it through
`innerAEquiv` using the constant tuple supplied by `innerPointNonempty`. -/
theorem section16_innerA_nonempty (input : Section16CompositionInput)
    (geom : Section16Geometry input) : Nonempty geom.innerA := by
  classical
  let tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point :=
    fun _ _ => Classical.choice geom.innerPointNonempty
  rcases geom.innerANonempty tuple with ⟨a⟩
  exact ⟨geom.innerAEquiv tuple a⟩

/-! ### Structural helper lemmas (degrees, edge/graph cardinalities) -/

/-- Card of a `Σ`-type subtype cut out by a base predicate `p` on the first
factor and a fiber predicate `q` on the second, as the sum over qualifying first
factors of the inner-fiber cards.  The combinatorial backbone of the composed
graph's product regularity (left/right degree all instantiate this).  (The
module `PCP.MRTwoQuery.Section18`, which this file does not import, proves the same
statement under the same name.) -/
theorem card_sigmaSubtype_and {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)]
    (p : α → Prop) [DecidablePred p] (q : (a : α) → β a → Prop)
    [∀ a, DecidablePred (q a)] :
    Fintype.card {e : (Σ a, β a) // p e.1 ∧ q e.1 e.2}
      = ∑ a ∈ Finset.univ.filter p, Fintype.card {b : β a // q a b} := by
  classical
  let E : {e : (Σ a, β a) // p e.1 ∧ q e.1 e.2} ≃
      Σ a : {a // p a}, {b : β a.1 // q a.1 b} :=
    { toFun := fun e => ⟨⟨e.1.1, e.2.1⟩, ⟨e.1.2, e.2.2⟩⟩
      invFun := fun e => ⟨⟨e.1.1, e.2.1⟩, ⟨e.1.2, e.2.2⟩⟩
      left_inv := by rintro ⟨⟨a, b⟩, hp, hq⟩; rfl
      right_inv := by rintro ⟨⟨a, hp⟩, b, hq⟩; rfl }
  rw [Fintype.card_congr E, Fintype.card_sigma]
  exact (Finset.sum_subtype (Finset.univ.filter p)
    (fun x => by simp [Finset.mem_filter])
    (fun a => Fintype.card {b : β a // q a b})).symm

/-- The inner instance `G_in^{b_out}`'s edge count is `|A_in| · degleft_in`: the
left-regular fiber sum over the inner left vertices (`output_leftDegree_eq`). -/
theorem section16_innerEdgeCard (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge) :
    @Fintype.card (section16InnerEdge input geom tupleD e_out)
        (section16InnerGraph input geom tupleD e_out).fintypeEdge
      = @Fintype.card (section16InnerGraph input geom tupleD e_out).A
          (section16InnerGraph input geom tupleD e_out).fintypeA
        * input.numeric.inner.params.degLeft := by
  classical
  let G_in := section16InnerGraph input geom tupleD e_out
  let := G_in.fintypeEdge
  change @Fintype.card G_in.Edge G_in.fintypeEdge =
    @Fintype.card G_in.A G_in.fintypeA * input.numeric.inner.params.degLeft
  have hfib : @Fintype.card
        G_in.Edge G_in.fintypeEdge
      = Fintype.card (Σ a_in : G_in.A, {e : G_in.Edge // G_in.left e = a_in}) :=
    (Fintype.card_congr
      (Equiv.sigmaFiberEquiv G_in.left)).symm
  rw [hfib, Fintype.card_sigma]
  have hinner : ∀ a_in : G_in.A,
      Fintype.card {e : G_in.Edge // G_in.left e = a_in}
        = input.numeric.inner.params.degLeft := fun a_in =>
    input.numeric.inner.output_leftDegree_eq _ a_in
  rw [Finset.sum_congr rfl (fun a_in _ => hinner a_in), Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

/-- **Product left-regularity** (paper step 4): the composed left
degree at `⟨a_out, a_in⟩` is `degleft_out · degleft_in`.  Proved via
`card_sigmaSubtype_and`: the Σ-edge fiber splits into qualifying outer out-edges
(count `degleft_out`, the outer left-regularity) times the inner left fiber
(count `degleft_in`, the inner left-regularity `output_leftDegree_eq`). -/
theorem section16_composedLeftDegree (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (section16ComposedGraph input geom tupleD).A) :
    (section16ComposedGraph input geom tupleD).leftDegreeAt a
      = input.numeric.outer.params.degLeft * input.numeric.inner.params.degLeft := by
  classical
  let : ∀ e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge,
      Fintype (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge :=
    fun e_out => (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
  have hsplit : (section16ComposedGraph input geom tupleD).leftDegreeAt a
      = Fintype.card {e : section16ComposedEdge input geom tupleD //
          (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1 = a.1 ∧
            geom.innerAEquiv (section16QueriedPoints input geom tupleD
                ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
                ((section16InnerInstance input geom tupleD e.1).evalGraph.base.graph.left e.2)
              = a.2} := by
    unfold ComposableConstraintGraph.leftDegreeAt
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun e => by
      constructor
      · intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2))
  have hcard := card_sigmaSubtype_and
    (α := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge)
    (β := fun e_out => (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge)
    (p := fun e_out =>
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out = a.1)
    (q := fun e_out e_in =>
      geom.innerAEquiv (section16QueriedPoints input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in) = a.2)
  rw [hsplit, hcard]
  have hinner : ∀ e_out, Fintype.card {e_in :
      (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge //
      geom.innerAEquiv (section16QueriedPoints input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in) = a.2}
        = input.numeric.inner.params.degLeft := by
    intro e_out
    have hcong : {e_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge //
        geom.innerAEquiv (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in) = a.2}
        ≃ {e_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge //
          (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in
            = (geom.innerAEquiv (section16QueriedPoints input geom tupleD
                ((input.numeric.outer.instanceOf
                  (geom.outerTuple tupleD)).evalGraph.graph.right e_out))).symm a.2} :=
      Equiv.subtypeEquivRight (fun e_in =>
        (Equiv.eq_symm_apply _).symm)
    rw [Fintype.card_congr hcong]
    have h := input.numeric.inner.output_leftDegree_eq
      (section16QueriedPoints input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
      ((geom.innerAEquiv (section16QueriedPoints input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          e_out))).symm a.2)
    rw [ComposableConstraintGraph.leftDegreeAt, ← Nat.card_eq_fintype_card] at h
    rw [← Nat.card_eq_fintype_card]
    exact h
  rw [Finset.sum_congr rfl (fun e_out _ => hinner e_out), Finset.sum_const, smul_eq_mul]
  have houter : (Finset.univ.filter (fun e_out =>
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out
        = a.1)).card
        = input.numeric.outer.params.degLeft := by
    have h := input.numeric.outer.output_leftDegree_eq (geom.outerTuple tupleD) a.1
    rwa [ComposableConstraintGraph.leftDegreeAt, Fintype.card_subtype] at h
  rw [houter, Nat.mul_comm]

/-- **Product right-regularity** (paper step 4): the composed right
degree at `⟨b_out, b_in⟩` is `degright_out · degright_in` — the symmetric
counterpart of `section16_composedLeftDegree`, via `card_sigmaSubtype_and` on
`right` with the inner (`output_rightDegree_eq`) and outer right-regularity. -/
theorem section16_composedRightDegree (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b : (section16ComposedGraph input geom tupleD).B) :
    (section16ComposedGraph input geom tupleD).rightDegreeAt b
      = input.numeric.outer.params.degRight * input.numeric.inner.params.degRight := by
  classical
  let : ∀ e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge,
      Fintype (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge :=
    fun e_out => (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
  have hsplit : (section16ComposedGraph input geom tupleD).rightDegreeAt b
      = Fintype.card {e : section16ComposedEdge input geom tupleD //
          (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1 = b.1 ∧
            geom.innerBEquiv (section16QueriedPoints input geom tupleD
                ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
                ((section16InnerInstance input geom tupleD e.1).evalGraph.base.graph.right e.2)
              = b.2} := by
    unfold ComposableConstraintGraph.rightDegreeAt
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun e => by
      constructor
      · intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2))
  have hcard := card_sigmaSubtype_and
    (α := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge)
    (β := fun e_out => (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge)
    (p := fun e_out =>
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out = b.1)
    (q := fun e_out e_in =>
      geom.innerBEquiv (section16QueriedPoints input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in) = b.2)
  rw [hsplit, hcard]
  have hinner : ∀ e_out, Fintype.card {e_in :
      (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge //
      geom.innerBEquiv (section16QueriedPoints input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in) = b.2}
        = input.numeric.inner.params.degRight := by
    intro e_out
    have hcong : {e_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge //
        geom.innerBEquiv (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in) = b.2}
        ≃ {e_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge //
          (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in
            = (geom.innerBEquiv (section16QueriedPoints input geom tupleD
                ((input.numeric.outer.instanceOf
                  (geom.outerTuple tupleD)).evalGraph.graph.right e_out))).symm b.2} :=
      Equiv.subtypeEquivRight (fun e_in =>
        (Equiv.eq_symm_apply _).symm)
    rw [Fintype.card_congr hcong]
    have h := input.numeric.inner.output_rightDegree_eq
      (section16QueriedPoints input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
      ((geom.innerBEquiv (section16QueriedPoints input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          e_out))).symm b.2)
    rw [ComposableConstraintGraph.rightDegreeAt, ← Nat.card_eq_fintype_card] at h
    rw [← Nat.card_eq_fintype_card]
    exact h
  rw [Finset.sum_congr rfl (fun e_out _ => hinner e_out), Finset.sum_const, smul_eq_mul]
  have houter : (Finset.univ.filter (fun e_out =>
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
        = b.1)).card
        = input.numeric.outer.params.degRight := by
    have h := input.numeric.outer.output_rightDegree_eq (geom.outerTuple tupleD) b.1
    rwa [ComposableConstraintGraph.rightDegreeAt, Fintype.card_subtype] at h
  rw [houter, Nat.mul_comm]

/-- The composed structural parameters, set to the §16 product bounds: `size = size_out·size_in`,
`block = degleft_out·block_in`, `degleft = degleft_out·degleft_in`, `degright =
degright_out·degright_in`, `depth = depth_out + 1`. -/
def section16ComposedParams (input : Section16CompositionInput) :
    RMReaderStructuralParameters where
  size := input.numeric.outer.params.size * input.numeric.inner.params.size
  block := input.numeric.outer.params.degLeft * input.numeric.inner.params.block
  degLeft := input.numeric.outer.params.degLeft * input.numeric.inner.params.degLeft
  degRight := input.numeric.outer.params.degRight * input.numeric.inner.params.degRight
  depth := input.numeric.outer.params.depth + 1
  size_pos :=
    Nat.mul_pos input.numeric.outer.params.size_pos input.numeric.inner.params.size_pos
  degLeft_pos :=
    Nat.mul_pos input.numeric.outer.params.degLeft_pos input.numeric.inner.params.degLeft_pos
  degRight_pos :=
    Nat.mul_pos input.numeric.outer.params.degRight_pos input.numeric.inner.params.degRight_pos

/-- **Product tuple-multiplicity regularity** (paper step 7): the
number of composed right vertices `⟨b_out,b_in⟩` with `tup_G = i` is the constant
`tupleMult_out · |B_in|` — the fiber `{b_out // tup = i} × B_in`. -/
theorem section16_composedTupleIndexBRegular (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (i : Fin input.numeric.outer.tupleCount) :
    Fintype.card {b : (section16ComposedGraph input geom tupleD).B //
        section16ComposedTupleIndex input geom tupleD b = i}
      = (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.tupleMultiplicity
          * @Fintype.card geom.innerB geom.innerBFintype := by
  classical
  let := geom.innerBFintype
  -- the fiber is {b_out // tupleIndex b_out = i} × B_in
  have hequiv : {b : (section16ComposedGraph input geom tupleD).B //
      section16ComposedTupleIndex input geom tupleD b = i}
      ≃ {b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B //
          (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.tupleIndex b_out = i}
        × geom.innerB :=
    { toFun := fun b => ⟨⟨b.1.1, b.2⟩, b.1.2⟩
      invFun := fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩
      left_inv := by rintro ⟨⟨b_out, b_in⟩, h⟩; rfl
      right_inv := by rintro ⟨⟨b_out, h⟩, b_in⟩; rfl }
  have hbout : Fintype.card
        {b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B //
          (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.tupleIndex b_out = i}
      = (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.tupleMultiplicity :=
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.tupleIndex_regular i
  rw [Fintype.card_congr hequiv, Fintype.card_prod, hbout]

/--
The composed graph viewed as a `RightComposableEvaluationGraph` (paper step 7):
the composed bipartite graph with its right-side tuple evaluation
`section16ComposedEval` (the inner B-evaluation truncated to the `k` vertex
queried positions), tuple index `tup_G(b) = tup_{G_out}(b_out)`, right-regular
degree `degright_out · degright_in`, and tuple multiplicity `tupleMult_out ·
|B_in|`.  This is the evaluation graph the composed `RightReaderLDRC` carries. -/
def section16ComposedEvalGraph (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point) :
    RightComposableEvaluationGraph geom.composedDomain (section16ComposedSigmaA input geom)
      input.numeric.inner.targetDomain input.numeric.outer.tupleArity
      input.numeric.outer.tupleCount tupleD where
  graph := section16ComposedGraph input geom tupleD
  tupleIndex := section16ComposedTupleIndex input geom tupleD
  eval := section16ComposedEval input geom tupleD
  evaluatorDegree :=
    input.numeric.outer.params.degRight * input.numeric.inner.params.degRight
  tupleMultiplicity :=
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.tupleMultiplicity
      * @Fintype.card geom.innerB geom.innerBFintype
  tupleMultiplicity_pos := by
    have := geom.innerBNonempty
    exact Nat.mul_pos
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.tupleMultiplicity_pos
      (@Fintype.card_pos geom.innerB geom.innerBFintype _)
  evaluatorDegree_eq := fun b => section16_composedRightDegree input geom tupleD b
  tupleIndex_regular := fun i => section16_composedTupleIndexBRegular input geom tupleD i

/-- The composed soundness constant used by the §16 soundness core.  It is the
sum of the Prop-16.2 target-assignment cover constant (`2·innerSoundnessConstant
+ 2`) and a `2·outerSoundnessConstant` outer-closure term.  The extra factor `2`
is the explicit slack for the paper's `l_in* = ceil(2b₁/δ^(b₂+2))` union count;
the paper states this term as `O(δ)`. -/
def section16ComposedSoundnessConstant (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point) : ℝ :=
  (2 * geom.innerSoundnessConstant + 2) +
    2 * (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).soundnessConstant

theorem section16ComposedSoundnessConstant_pos (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point) :
    0 < section16ComposedSoundnessConstant input geom tupleD := by
  unfold section16ComposedSoundnessConstant
  have hin : (0 : ℝ) ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
  have hout : 0 < (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).soundnessConstant :=
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).soundnessConstant_pos
  linarith

/-- Construction-level uniform bound for the §16 composed soundness constant. -/
def section16ComposedAlgorithmSoundnessConstant (input : Section16CompositionInput)
    (geom : Section16Geometry input) : ℝ :=
  (2 * geom.innerSoundnessConstant + 2) + 2 * input.numeric.outer.soundnessConstant

theorem section16ComposedAlgorithmSoundnessConstant_pos (input : Section16CompositionInput)
    (geom : Section16Geometry input) :
    0 < section16ComposedAlgorithmSoundnessConstant input geom := by
  unfold section16ComposedAlgorithmSoundnessConstant
  have hin : (0 : ℝ) ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
  have hout : 0 < input.numeric.outer.soundnessConstant :=
    input.numeric.outer.soundnessConstant_pos
  linarith

theorem section16ComposedSoundnessConstant_le_algorithm (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point) :
    section16ComposedSoundnessConstant input geom tupleD ≤
      section16ComposedAlgorithmSoundnessConstant input geom := by
  unfold section16ComposedSoundnessConstant section16ComposedAlgorithmSoundnessConstant
  have hout :=
    input.numeric.outer.output_soundnessConstant_le (geom.outerTuple tupleD)
  linarith

/-! ### Section-16 list-decoding soundness core -/

/-- The outer confidence parameter
`δ_out = (1/(2 b₁²)) · δ^(2 b₂ + 3)` of the paper. -/
def section16OuterThreshold (input : Section16CompositionInput) (δ : ℝ) : ℝ :=
  (1 / (2 * input.numeric.b₁ ^ (2 : ℕ))) *
    Real.rpow δ (2 * input.numeric.b₂ + 3)

/-- The padded inner-list index count `⌊b₁/δ^b₂⌋` used for the `i₀` blocks.
The paper writes `l_in = ⌊b₁/δ^b₂⌋` and pads the per-`b_out` lists to this length. -/
def section16InnerListLen (input : Section16CompositionInput) (δ : ℝ) : ℕ :=
  Nat.floor (input.numeric.b₁ / Real.rpow δ input.numeric.b₂)

/-- The target outer-assignment count
`l_in* = ⌈2 b₁ / δ^(b₂+2)⌉` of the paper. -/
def section16TargetOuterListLen (input : Section16CompositionInput) (δ : ℝ) : ℕ :=
  ⌈2 * input.numeric.b₁ / Real.rpow δ (input.numeric.b₂ + 2)⌉₊

/-- The projection-step candidate-list budget
`l'_in = ⌊(2/δ) · l_max,in(δ)⌋` of the paper. -/
def section16ProjectionListLen (input : Section16CompositionInput) (δ : ℝ) : ℕ :=
  Nat.floor ((2 / δ) * input.numeric.inner.quality.listMax.bound δ)

theorem section16OuterThreshold_pos (input : Section16CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) :
    0 < section16OuterThreshold input δ := by
  unfold section16OuterThreshold
  exact lemma161ListMax_arg_pos input.numeric.b₁_ge_one hδ0

theorem section16OuterThreshold_lt_one (input : Section16CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    section16OuterThreshold input δ < 1 := by
  unfold section16OuterThreshold
  exact lemma161ListMax_arg_lt_one input.numeric.b₁_ge_one input.numeric.b₂_ge_one hδ0 hδ1

/-- The composed §16 `δ_min` dominates the inner reader's `δ_min`, since the
inner threshold is the first component of `lemma161DeltaMin`. -/
theorem section16_innerDeltaMin_le (input : Section16CompositionInput)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) :
    input.numeric.inner.quality.deltaMin ≤ δ := by
  refine le_trans ?_ hδ
  unfold section16ComposedQuality lemma161DeltaMin max3
  exact le_max_left _ _

/-- The third term of the `max3` in `lemma161DeltaMin` gives Lemma 6.8's point-decoding
side condition for the inner RM-RPR:
`2 * sqrt(ε) ≤ δ / l_max,in(δ)`.  The proof follows the paper:
use the polynomial inner list bound `l_max,in(δ) ≤ b₁/δ^b₂` and the threshold
`(2 b₁ sqrt(d₁'/|F|))^(1/(b₂+1)) ≤ δ`; the stored geometry distance
`innerCodeRelativeDistance` is bounded by `d₁'/|F|`. -/
theorem section16_projectionSideCondition (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) :
    2 * Real.sqrt geom.innerCodeRelativeDistance ≤
      δ / input.numeric.inner.quality.listMax.bound δ := by
  set b₁ := input.numeric.b₁ with hb₁def
  set b₂ := input.numeric.b₂ with hb₂def
  set U : ℝ :=
    (input.numeric.outer.target.decodingDegree : ℝ) /
      (input.numeric.outer.target.fieldCard : ℝ) with hUdef
  have hδ0 : 0 < δ := lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ
  have hb₁_ge : (1 : ℝ) ≤ b₁ := by rw [hb₁def]; exact input.numeric.b₁_ge_one
  have hb₂_ge : (1 : ℝ) ≤ b₂ := by rw [hb₂def]; exact input.numeric.b₂_ge_one
  have hb₁0 : 0 < b₁ := lt_of_lt_of_le one_pos hb₁_ge
  have hp0 : 0 < b₂ + 1 := by linarith
  have hfield0 : (0 : ℝ) < input.numeric.outer.target.fieldCard := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one input.numeric.outer.target.one_lt_fieldCard
  have hdec0 : (0 : ℝ) < input.numeric.outer.target.decodingDegree := by
    have hnat : 0 < input.numeric.outer.target.decodingDegree :=
      lt_of_lt_of_le input.numeric.outer.target.encodingDegree_pos
        input.numeric.outer.target.encodingDegree_le_decodingDegree
    exact_mod_cast hnat
  have hU0 : 0 < U := by
    rw [hUdef]
    exact div_pos hdec0 hfield0
  have hρU : geom.innerCodeRelativeDistance ≤ U := by
    rw [hUdef]
    calc geom.innerCodeRelativeDistance
        ≤ (input.numeric.inner.source.decodingDegree : ℝ) /
            (input.numeric.inner.source.fieldCard : ℝ) :=
          geom.innerCodeRelativeDistance_le
      _ = (input.numeric.outer.target.decodingDegree : ℝ) /
            (input.numeric.outer.target.fieldCard : ℝ) := by
          rw [input.numeric.inner_source_eq]
  have hsqrtρU :
      Real.sqrt geom.innerCodeRelativeDistance ≤ Real.sqrt U :=
    Real.sqrt_le_sqrt hρU
  have hleftρU :
      2 * Real.sqrt geom.innerCodeRelativeDistance ≤ 2 * Real.sqrt U := by
    nlinarith [hsqrtρU, Real.sqrt_nonneg geom.innerCodeRelativeDistance, Real.sqrt_nonneg U]
  have hterm :
      Real.rpow (2 * b₁ * Real.sqrt U) (1 / (b₂ + 1)) ≤ δ := by
    have hmax :
        Real.rpow
          (2 * input.numeric.b₁ *
            Real.sqrt
              ((input.numeric.outer.target.decodingDegree : ℝ) /
                (input.numeric.outer.target.fieldCard : ℝ)))
          (1 / (input.numeric.b₂ + 1))
            ≤ (section16ComposedQuality input).deltaMin := by
      unfold section16ComposedQuality lemma161DeltaMin max3
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hmax' :
        Real.rpow (2 * b₁ * Real.sqrt U) (1 / (b₂ + 1))
            ≤ (section16ComposedQuality input).deltaMin := by
      rw [hb₁def, hb₂def, hUdef]
      exact hmax
    exact le_trans hmax' hδ
  have hB0 : 0 < 2 * b₁ * Real.sqrt U := by
    have hsqrtU0 : 0 < Real.sqrt U := Real.sqrt_pos.2 hU0
    positivity
  have hBlt : 2 * b₁ * Real.sqrt U < 1 := by
    by_contra hnot
    have hBge : (1 : ℝ) ≤ 2 * b₁ * Real.sqrt U := le_of_not_gt hnot
    have hexp0 : 0 ≤ 1 / (b₂ + 1) := by positivity
    have hone : (1 : ℝ) ≤
        Real.rpow (2 * b₁ * Real.sqrt U) (1 / (b₂ + 1)) := by
      simpa [Real.one_rpow] using Real.one_le_rpow hBge hexp0
    linarith
  have hB_le :
      2 * b₁ * Real.sqrt U ≤ Real.rpow δ (b₂ + 1) := by
    exact rpow_le_of_rpow_le_of_small'
      hB0 hBlt hp0 (le_refl (1 / (b₂ + 1))) hterm
  have hLpos : 0 < input.numeric.inner.quality.listMax.bound δ :=
    input.numeric.inner.quality.listMax.positive δ hδ0 hδ1
  have hLle :
      input.numeric.inner.quality.listMax.bound δ ≤ b₁ / Real.rpow δ b₂ := by
    rw [hb₁def, hb₂def]
    exact input.numeric.inner_list_bound δ hδ0 hδ1
  have hpow : Real.rpow δ (b₂ + 1) = Real.rpow δ b₂ * δ := by
    have h := Real.rpow_add hδ0 b₂ 1
    rw [Real.rpow_one] at h
    exact h
  have hrewrite :
      Real.rpow δ (b₂ + 1) / b₁ =
        δ / (b₁ / Real.rpow δ b₂) := by
    rw [hpow]
    field_simp [ne_of_gt hb₁0, ne_of_gt (Real.rpow_pos_of_pos hδ0 b₂)]
  have hdiv_mono :
      δ / (b₁ / Real.rpow δ b₂) ≤
        δ / input.numeric.inner.quality.listMax.bound δ := by
    exact div_le_div_of_nonneg_left (le_of_lt hδ0) hLpos hLle
  have hsideU :
      2 * Real.sqrt U ≤ δ / input.numeric.inner.quality.listMax.bound δ := by
    calc 2 * Real.sqrt U
        ≤ Real.rpow δ (b₂ + 1) / b₁ := by
          rw [le_div_iff₀ hb₁0]
          nlinarith [hB_le]
      _ = δ / (b₁ / Real.rpow δ b₂) := hrewrite
      _ ≤ δ / input.numeric.inner.quality.listMax.bound δ := hdiv_mono
  exact le_trans hleftρU hsideU

/-- The composed §16 `δ_min` makes the outer list-decoding call at
`δ_out = section16OuterThreshold input δ` admissible.  This is the numeric content of the
paper's choice of `δ_out`, derived from the second term of the `max3` in
`lemma161DeltaMin`. -/
theorem section16_outerThreshold_admissible (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) :
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).quality.deltaMin
      ≤ section16OuterThreshold input δ := by
  rw [input.numeric.outer.output_quality_eq (geom.outerTuple tupleD)]
  set b₁ := input.numeric.b₁ with hb₁def
  set b₂ := input.numeric.b₂ with hb₂def
  set dOut := input.numeric.outer.quality.deltaMin with hdOut
  set p : ℝ := 2 * b₂ + 3 with hpdef
  set B : ℝ := 2 * b₁ ^ (2 : ℕ) * dOut with hBdef
  have hb₁_ge : (1 : ℝ) ≤ b₁ := by rw [hb₁def]; exact input.numeric.b₁_ge_one
  have hb₂_ge : (1 : ℝ) ≤ b₂ := by rw [hb₂def]; exact input.numeric.b₂_ge_one
  have hb₁0 : 0 < b₁ := lt_of_lt_of_le one_pos hb₁_ge
  have hdOut0 : 0 < dOut := by rw [hdOut]; exact input.numeric.outer.quality.deltaMin_pos
  have hp0 : 0 < p := by rw [hpdef]; linarith
  have hB0 : 0 < B := by
    rw [hBdef]
    positivity
  have hterm :
      Real.rpow B (1 / p) ≤ δ := by
    have hmax :
        Real.rpow (2 * input.numeric.b₁ ^ (2 : ℕ) * input.numeric.outer.quality.deltaMin)
            (1 / (2 * input.numeric.b₂ + 3))
          ≤ (section16ComposedQuality input).deltaMin := by
      unfold section16ComposedQuality lemma161DeltaMin max3
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hmax' :
        Real.rpow B (1 / p) ≤ (section16ComposedQuality input).deltaMin := by
      rw [hBdef, hpdef, hb₁def, hb₂def, hdOut]
      exact hmax
    exact le_trans hmax' hδ
  have hδ0 : 0 < δ := lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ
  have hBlt : B < 1 := by
    by_contra hnot
    have hBge : (1 : ℝ) ≤ B := le_of_not_gt hnot
    have hexp0 : 0 ≤ 1 / p := by positivity
    have hone : (1 : ℝ) ≤ Real.rpow B (1 / p) := by
      simpa [Real.one_rpow] using Real.one_le_rpow hBge hexp0
    linarith
  have hB_le : B ≤ Real.rpow δ p :=
    rpow_le_of_rpow_le_of_small' hB0 hBlt hp0 (le_refl _) hterm
  unfold section16OuterThreshold
  have hB_le' :
      2 * input.numeric.b₁ ^ (2 : ℕ) * input.numeric.outer.quality.deltaMin
        ≤ Real.rpow δ (2 * input.numeric.b₂ + 3) := by
    calc 2 * input.numeric.b₁ ^ (2 : ℕ) * input.numeric.outer.quality.deltaMin
        = B := by rw [hBdef, hb₁def, hdOut]
      _ ≤ Real.rpow δ p := hB_le
      _ = Real.rpow δ (2 * input.numeric.b₂ + 3) := by rw [hpdef, hb₂def]
  have hden_pos : 0 < 2 * input.numeric.b₁ ^ (2 : ℕ) := by
    have hb₁pos : 0 < input.numeric.b₁ := lt_of_lt_of_le one_pos input.numeric.b₁_ge_one
    positivity
  rw [show (1 / (2 * input.numeric.b₁ ^ (2 : ℕ))) *
          Real.rpow δ (2 * input.numeric.b₂ + 3)
        = Real.rpow δ (2 * input.numeric.b₂ + 3) /
          (2 * input.numeric.b₁ ^ (2 : ℕ)) by
        field_simp [ne_of_gt hden_pos]]
  rw [le_div_iff₀ hden_pos]
  calc input.numeric.outer.quality.deltaMin * (2 * input.numeric.b₁ ^ (2 : ℕ))
      = 2 * input.numeric.b₁ ^ (2 : ℕ) * input.numeric.outer.quality.deltaMin := by ring
    _ ≤ Real.rpow δ (2 * input.numeric.b₂ + 3) := hB_le'

theorem section16InnerListLen_le (input : Section16CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) :
    (section16InnerListLen input δ : ℝ) ≤
      input.numeric.b₁ / Real.rpow δ input.numeric.b₂ := by
  unfold section16InnerListLen
  exact Nat.floor_le (le_of_lt (div_pos
    (lt_of_lt_of_le one_pos input.numeric.b₁_ge_one) (Real.rpow_pos_of_pos hδ0 _)))

theorem section16TargetOuterListLen_le_twice (input : Section16CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (section16TargetOuterListLen input δ : ℝ) ≤
      2 * (2 * input.numeric.b₁ / Real.rpow δ (input.numeric.b₂ + 2)) := by
  unfold section16TargetOuterListLen
  set R : ℝ := 2 * input.numeric.b₁ / Real.rpow δ (input.numeric.b₂ + 2) with hR
  have hR0 : 0 ≤ R := by
    rw [hR]
    have hb₁0 : 0 < input.numeric.b₁ := lt_of_lt_of_le one_pos input.numeric.b₁_ge_one
    exact le_of_lt (div_pos (by nlinarith) (Real.rpow_pos_of_pos hδ0 _))
  have hRge : 1 ≤ R := by
    rw [hR]
    have hpow0 : 0 < Real.rpow δ (input.numeric.b₂ + 2) := Real.rpow_pos_of_pos hδ0 _
    have hpow1 : Real.rpow δ (input.numeric.b₂ + 2) ≤ 1 :=
      Real.rpow_le_one (le_of_lt hδ0) (le_of_lt hδ1) (by linarith [input.numeric.b₂_ge_one])
    rw [le_div_iff₀ hpow0]
    nlinarith [input.numeric.b₁_ge_one, hpow1]
  have hceil : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one hR0
  have hRplus : R + 1 ≤ 2 * R := by linarith
  rw [hR]
  exact le_trans (le_of_lt hceil) hRplus

/-- The paper's `l'_in` list from Proposition 16.3 is bounded by
`2 b₁ / δ^(b₂+1)`, using the polynomial bound
`l_max,in(δ) ≤ b₁ / δ^b₂`. -/
theorem section16ProjectionListLen_le (input : Section16CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (section16ProjectionListLen input δ : ℝ) ≤
      2 * input.numeric.b₁ / Real.rpow δ (input.numeric.b₂ + 1) := by
  unfold section16ProjectionListLen
  have hlpos : 0 < input.numeric.inner.quality.listMax.bound δ :=
    input.numeric.inner.quality.listMax.positive δ hδ0 hδ1
  have hfloor :
      (Nat.floor ((2 / δ) * input.numeric.inner.quality.listMax.bound δ) : ℝ) ≤
        (2 / δ) * input.numeric.inner.quality.listMax.bound δ :=
    Nat.floor_le (mul_nonneg (by positivity) (le_of_lt hlpos))
  have hpoly :
      input.numeric.inner.quality.listMax.bound δ
        ≤ input.numeric.b₁ / Real.rpow δ input.numeric.b₂ :=
    input.numeric.inner_list_bound δ hδ0 hδ1
  have hmul :
      (2 / δ) * input.numeric.inner.quality.listMax.bound δ
        ≤ (2 / δ) * (input.numeric.b₁ / Real.rpow δ input.numeric.b₂) :=
    mul_le_mul_of_nonneg_left hpoly (by positivity)
  have hpow : Real.rpow δ (input.numeric.b₂ + 1)
      = Real.rpow δ input.numeric.b₂ * δ := by
    have h := Real.rpow_add hδ0 input.numeric.b₂ 1
    rw [Real.rpow_one] at h
    exact h
  calc
    (Nat.floor ((2 / δ) * input.numeric.inner.quality.listMax.bound δ) : ℝ)
        ≤ (2 / δ) * input.numeric.inner.quality.listMax.bound δ := hfloor
    _ ≤ (2 / δ) * (input.numeric.b₁ / Real.rpow δ input.numeric.b₂) := hmul
    _ = 2 * input.numeric.b₁ / Real.rpow δ (input.numeric.b₂ + 1) := by
      rw [hpow]
      field_simp [ne_of_gt hδ0, ne_of_gt (Real.rpow_pos_of_pos hδ0 input.numeric.b₂)]

/-- The Prop-16.4 potential-drain inequality
`l'_in - δ · l_in* ≤ 0`, stated as `l'_in ≤ δ·l_in*`.  This is the numeric fact
that forces the greedy uncovered-assignment process to halt by iteration
`l_in* + 1`. -/
theorem section16ProjectionListLen_le_delta_targetOuterListLen
    (input : Section16CompositionInput) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (section16ProjectionListLen input δ : ℝ) ≤
      δ * (section16TargetOuterListLen input δ : ℝ) := by
  have hproj := section16ProjectionListLen_le input hδ0 hδ1
  have hceil :
      2 * input.numeric.b₁ / Real.rpow δ (input.numeric.b₂ + 2)
        ≤ (section16TargetOuterListLen input δ : ℝ) := by
    unfold section16TargetOuterListLen
    exact Nat.le_ceil _
  have hmul :
      δ * (2 * input.numeric.b₁ / Real.rpow δ (input.numeric.b₂ + 2))
        ≤ δ * (section16TargetOuterListLen input δ : ℝ) :=
    mul_le_mul_of_nonneg_left hceil (le_of_lt hδ0)
  have hpow : Real.rpow δ (input.numeric.b₂ + 2)
      = Real.rpow δ (input.numeric.b₂ + 1) * δ := by
    rw [show input.numeric.b₂ + 2 = input.numeric.b₂ + 1 + 1 by ring]
    have h := Real.rpow_add hδ0 (input.numeric.b₂ + 1) 1
    rw [Real.rpow_one] at h
    exact h
  have hrewrite :
      δ * (2 * input.numeric.b₁ / Real.rpow δ (input.numeric.b₂ + 2))
        = 2 * input.numeric.b₁ / Real.rpow δ (input.numeric.b₂ + 1) := by
    rw [hpow]
    field_simp [ne_of_gt hδ0, ne_of_gt (Real.rpow_pos_of_pos hδ0 (input.numeric.b₂ + 1))]
  exact le_trans hproj (le_trans (le_of_eq hrewrite.symm) hmul)

/-- The outer-union absorption with the paper's `ceil` slack:
`l_in · l_in* · δ_out ≤ 2δ`. -/
theorem section16OuterThreshold_absorption (input : Section16CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((section16InnerListLen input δ : ℝ) *
        (section16TargetOuterListLen input δ : ℝ)) *
      section16OuterThreshold input δ ≤ 2 * δ := by
  set b₁ := input.numeric.b₁ with hb₁def
  set b₂ := input.numeric.b₂ with hb₂def
  have hb₁_ge : (1 : ℝ) ≤ b₁ := by rw [hb₁def]; exact input.numeric.b₁_ge_one
  have hb₁0 : 0 < b₁ := lt_of_lt_of_le one_pos hb₁_ge
  have hpow₁0 : 0 < Real.rpow δ b₂ := Real.rpow_pos_of_pos hδ0 _
  have hpow₂0 : 0 < Real.rpow δ (b₂ + 2) := Real.rpow_pos_of_pos hδ0 _
  have hL :
      (section16InnerListLen input δ : ℝ) ≤ b₁ / Real.rpow δ b₂ := by
    rw [hb₁def, hb₂def]
    exact section16InnerListLen_le input hδ0
  have hJ :
      (section16TargetOuterListLen input δ : ℝ)
        ≤ 2 * (2 * b₁ / Real.rpow δ (b₂ + 2)) := by
    rw [hb₁def, hb₂def]
    exact section16TargetOuterListLen_le_twice input hδ0 hδ1
  have htheta0 : 0 ≤ section16OuterThreshold input δ :=
    le_of_lt (section16OuterThreshold_pos input hδ0)
  have hJ0 : 0 ≤ (section16TargetOuterListLen input δ : ℝ) := Nat.cast_nonneg _
  have hprod_le :
      (section16InnerListLen input δ : ℝ) *
          (section16TargetOuterListLen input δ : ℝ)
        ≤ (b₁ / Real.rpow δ b₂) *
          (2 * (2 * b₁ / Real.rpow δ (b₂ + 2))) := by
    apply mul_le_mul hL hJ hJ0
    positivity
  have hpow_split :
      Real.rpow δ (2 * b₂ + 3)
        = Real.rpow δ b₂ * Real.rpow δ (b₂ + 2) * δ := by
    have h1 := Real.rpow_add hδ0 b₂ (b₂ + 3)
    have h2 := Real.rpow_add hδ0 (b₂ + 2) 1
    rw [Real.rpow_one] at h2
    have h2' : Real.rpow δ (b₂ + 3) = Real.rpow δ (b₂ + 2) * δ := by
      calc Real.rpow δ (b₂ + 3)
          = Real.rpow δ ((b₂ + 2) + 1) := by ring_nf
        _ = Real.rpow δ (b₂ + 2) * δ := h2
    calc Real.rpow δ (2 * b₂ + 3)
        = Real.rpow δ (b₂ + (b₂ + 3)) := by ring_nf
      _ = Real.rpow δ b₂ * Real.rpow δ (b₂ + 3) := h1
      _ = Real.rpow δ b₂ * (Real.rpow δ (b₂ + 2) * δ) := by rw [h2']
      _ = Real.rpow δ b₂ * Real.rpow δ (b₂ + 2) * δ := by ring
  have htarget :
      (b₁ / Real.rpow δ b₂) *
          (2 * (2 * b₁ / Real.rpow δ (b₂ + 2))) *
        section16OuterThreshold input δ = 2 * δ := by
    unfold section16OuterThreshold
    rw [hb₁def, hb₂def, ← hb₁def, ← hb₂def]
    rw [hpow_split]
    field_simp [ne_of_gt hb₁0, ne_of_gt hpow₁0, ne_of_gt hpow₂0]
  calc ((section16InnerListLen input δ : ℝ) *
          (section16TargetOuterListLen input δ : ℝ)) *
        section16OuterThreshold input δ
      ≤ ((b₁ / Real.rpow δ b₂) *
          (2 * (2 * b₁ / Real.rpow δ (b₂ + 2)))) *
        section16OuterThreshold input δ :=
          mul_le_mul_of_nonneg_right hprod_le htheta0
    _ = 2 * δ := htarget

/-- The inner right assignment induced by a composed right assignment at an
outer right vertex `b_out`. -/
def section16InducedInnerCBAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B) :
    (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.B →
      input.numeric.inner.targetDomain.Decoded :=
  fun b_in =>
    CB (b_out,
      geom.innerBEquiv (section16QueriedPoints input geom tupleD b_out) b_in)

/-- A default inner-source value for the arbitrary case of the paper's
projection point-evaluation function.  The paper uses an arbitrary field
element when the composed left vertex is unsatisfied; the framework obtains one
from a decoded inner word and a nonempty point space. -/
noncomputable def section16DefaultInnerValue (input : Section16CompositionInput)
    (geom : Section16Geometry input) : input.numeric.inner.sourceDomain.Value :=
  (Classical.choice geom.innerSourceDecodedNonempty).1
    (Classical.choice geom.innerPointNonempty)

/-- A default inner tuple, used only to instantiate tuple-independent uniform
point-association facts such as the repetition-distance condition. -/
noncomputable def section16DefaultInnerTuple (input : Section16CompositionInput)
    (geom : Section16Geometry input) :
    Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point :=
  fun _ _ => Classical.choice geom.innerPointNonempty

/-- **The point-evaluation function `pe(a_in)` of Proposition 16.3.**  For fixed
`(a_out, ξ_out)`, if the composed left vertex `(a_out,a_in)` is satisfied under
`CA`, then `pe(a_in)` is the value assigned by the composed tree-SAT witness to
the leaf `ξ_out`, transported back to the inner source value carrier.  If the
vertex is not satisfied, the paper chooses an arbitrary field element. -/
noncomputable def section16ProjectionPointEvalAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (xi_out : input.outerTree.Omega)
    (a_in : geom.innerA) : input.numeric.inner.sourceDomain.Value := by
  classical
  exact if hsat : (section16ComposedGraph input geom tupleD).sat (a_out, a_in) (CA (a_out, a_in)) then
    let nodeVal := Classical.choose hsat.2
    geom.innerValueEquiv.symm
      (nodeVal ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).nodeAt
        (geom.omegaToLeaf (geom.outerTuple tupleD) a_out xi_out)
        ⟨(input.outerTree.treeShape (geom.outerTuple tupleD) a_out).depth,
          Nat.lt_succ_self _⟩))
  else
    section16DefaultInnerValue input geom

/-- The paper's Prop-16.3 candidate list
`f_{a_out,ξ_out,1},…,f_{a_out,ξ_out,l'_in}`: the Plotkin agreement list of
Lemma 6.8 for the explicit point-evaluation function above. -/
noncomputable def section16ProjectionCandidateList (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (xi_out : input.outerTree.Omega)
    (δ : ℝ) : Finset input.numeric.inner.sourceDomain.Decoded := by
  classical
  letI := geom.innerAFintype
  exact pointAgreementList geom.innerPointAssoc
    (section16ProjectionPointEvalAt input geom tupleD CA a_out xi_out)
    (δ / input.numeric.inner.quality.listMax.bound δ)

/-- The Prop-16.3 point-evaluation function for the inner fiber over `e_out`.
For a fixed composed left assignment `CA`, it is the inner RM-RPR `evalp` value
of the induced inner left assignment.  In the paper this is described as the
tree-implied value `σ(ξ_out)` on satisfied composed vertices; the equality of
that tree value with this `evalp` value is `section16_composedSat_pointEval_eq_leafNode`,
used in the Prop-16.4 compatibility step. -/
def section16ProjectionPointEval (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded) :
    (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.A →
      input.numeric.inner.sourceDomain.Value :=
  fun a_in =>
    (section16InnerInstance input geom tupleD e_out).evalGraph.evalPoint a_in
      (section16InducedInnerCA input geom tupleD e_out CA a_in)

/-- **Tree-SAT point-evaluation bridge for Prop 16.3.**  The full composed
tree-SAT predicate identifies the inner RM-RPR point evaluation on the fiber of
`e_out` with the node value at the corresponding outer-tree leaf
`label(e_out)`.  This is the paper's identity
`evalp_{G_in^{b_out}}(a_in,C_{A_in,e_out}(a_in)) = pe(a_in)`. -/
theorem section16_composedSat_pointEval_eq_leafNode (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge)
    (a_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.A)
    (hsat : (section16ComposedGraph input geom tupleD).sat
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out,
        geom.innerAEquiv (section16QueriedPoints input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
          a_in)
      (CA ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out,
        geom.innerAEquiv (section16QueriedPoints input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
          a_in))) :
    ∃ nodeVal : (input.outerTree.treeShape (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)).Node →
        input.numeric.outer.targetDomain.Value,
      geom.innerValueEquiv (section16ProjectionPointEval input geom tupleD e_out CA a_in) =
        nodeVal ((input.outerTree.treeShape (geom.outerTuple tupleD)
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)).nodeAt
          (geom.omegaToLeaf (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
            (geom.readerOmega (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out)))
          ⟨(input.outerTree.treeShape (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)).depth,
            Nat.lt_succ_self _⟩) := by
  classical
  dsimp [section16ComposedGraph] at hsat
  unfold section16ComposedSat at hsat
  obtain ⟨_hinner, nodeVal, _hpath, hleaf⟩ := hsat
  refine ⟨nodeVal, ?_⟩
  have hleaf' := hleaf (section16OuterEdgeIndex input geom tupleD e_out)
  have hindex :
      (geom.outEdges (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out))
          (section16OuterEdgeIndex input geom tupleD e_out) = ⟨e_out, rfl⟩ := by
    unfold section16OuterEdgeIndex
    exact Equiv.apply_symm_apply _ _
  unfold section16ComposedLeafPointEval section16OuterLeafAtIndex at hleaf'
  rw [hindex] at hleaf'
  have ha : (geom.innerAEquiv (section16QueriedPoints input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          e_out))).symm ((geom.innerAEquiv (section16QueriedPoints input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          e_out))) a_in) = a_in := Equiv.symm_apply_apply _ _
  simpa [section16ProjectionPointEval, section16InducedInnerCA, section16InnerSigmaAAt,
    section16OuterEdgeIndex, section16InnerInstance, section16InnerInstanceAt, ha] using hleaf'

/-- **Checked-path readout from composed tree-SAT.**  If a composed edge is
satisfied and its inner component reads an inner-source message `f`, then along
every outer-tree depth the value of `f` at the corresponding outer ancestor
point agrees with the node-value table supplied by the full composed `sat`
predicate.  This is the compatibility statement used by the greedy
Prop-16.4 covering step. -/
theorem section16_satisfied_read_pathValue_eq_node (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    (e : section16ComposedEdge input geom tupleD)
    (f : input.numeric.inner.sourceDomain.Decoded)
    (hsat : (section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e)
    (hread :
      (section16InnerInstance input geom tupleD e.1).evalGraph.EdgeReadsUnder
        (section16InducedInnerCA input geom tupleD e.1 CA)
        (section16InducedInnerCBAt input geom tupleD CB
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
        e.2 f)
    (h : Fin input.numeric.outer.params.depth) :
    ∃ nodeVal : (input.outerTree.treeShape (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)).Node →
        input.numeric.outer.targetDomain.Value,
      geom.innerValueEquiv
          (f.1 (geom.innerSourceEquiv.symm
            (input.outerTree.pointSpec (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
              (geom.omegaToLeaf (geom.outerTuple tupleD)
                ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
                (geom.readerOmega (geom.outerTuple tupleD)
                  ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1)))
              h))) =
        nodeVal ((input.outerTree.treeShape (geom.outerTuple tupleD)
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)).nodeAt
          (geom.omegaToLeaf (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
            (geom.readerOmega (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1)))
          ⟨h.1, by
            rw [input.outerTree.treeShape_depth_eq (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)]
            exact Nat.lt_succ_of_lt h.2⟩) := by
  classical
  rcases e with ⟨e_out, e_in⟩
  unfold ComposableConstraintGraph.SatisfiesEdgeUnder ComposableConstraintGraph.SatisfiesEdge at hsat
  dsimp [section16ComposedGraph] at hsat
  have htree := hsat.1
  unfold section16ComposedSat at htree
  obtain ⟨_hinner, nodeVal, hpath, _hleaf⟩ := htree
  refine ⟨nodeVal, ?_⟩
  let tupleIn := section16QueriedPoints input geom tupleD
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)
  let slot := section16EdgeSlot input (geom.edgePathSlot (geom.outerTuple tupleD) e_out h)
  have hpath' := hpath (section16OuterEdgeIndex input geom tupleD e_out)
    (geom.innerLabelEquiv tupleIn
      ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)) h
  have hindex :
      (geom.outEdges (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out))
          (section16OuterEdgeIndex input geom tupleD e_out) = ⟨e_out, rfl⟩ := by
    unfold section16OuterEdgeIndex
    exact Equiv.apply_symm_apply _ _
  unfold section16ComposedPathEval section16OuterLeafAtIndex at hpath'
  rw [hindex] at hpath'
  have hslotEval :
      geom.innerEvalAtSlot tupleIn
          (geom.innerProj
            (geom.innerAEquiv tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in))
            (section16RestrictSigmaA input geom
              (CA ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out,
                geom.innerAEquiv tupleIn
                  ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)))
              (section16OuterEdgeIndex input geom tupleD e_out))
            (geom.innerLabelEquiv tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)))
          slot =
        f.1 (geom.innerSourceEquiv.symm
          (input.outerTree.pointSpec (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
            (geom.omegaToLeaf (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
              (geom.readerOmega (geom.outerTuple tupleD)
                ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out)))
            h)) := by
    calc
      geom.innerEvalAtSlot tupleIn
          (geom.innerProj
            (geom.innerAEquiv tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in))
            (section16RestrictSigmaA input geom
              (CA ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out,
                geom.innerAEquiv tupleIn
                  ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)))
              (section16OuterEdgeIndex input geom tupleD e_out))
            (geom.innerLabelEquiv tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)))
          slot
          =
        (section16InnerInstance input geom tupleD e_out).evalGraph.base.eval
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in)
          (geom.innerProj
            (geom.innerAEquiv tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in))
            (section16RestrictSigmaA input geom
              (CA ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out,
                geom.innerAEquiv tupleIn
                  ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)))
              (section16OuterEdgeIndex input geom tupleD e_out))
            (geom.innerLabelEquiv tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)))
          slot := by
            exact geom.innerEvalAtSlot_eq tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in)
              _ slot
      _ =
        (section16InnerInstance input geom tupleD e_out).evalGraph.base.eval
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in)
          (section16InducedInnerCBAt input geom tupleD CB
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in))
          slot := by
            rw [hsat.2]
            simp [section16InducedInnerCBAt]
      _ =
        f.1 (tupleIn
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.tupleIndex
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in))
          slot) := by
            unfold RightTuplePointEvaluationGraph.EdgeReadsUnder
              RightTuplePointEvaluationGraph.EdgeReads at hread
            exact hread.1 slot
      _ =
        f.1 (geom.innerSourceEquiv.symm
          (input.outerTree.pointSpec (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
            (geom.omegaToLeaf (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
              (geom.readerOmega (geom.outerTuple tupleD)
                ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out)))
            h)) := by
            simp [tupleIn, section16QueriedPoints, slot, section16EdgeSlot,
              geom.edgeQueriedPoint_spec]
  rw [← hslotEval]
  exact hpath'

/-- The canonical Prop-16.3 point-evaluation function matches the induced inner
left assignment by definition.  This supplies Lemma 6.8's `PointEvalMatches`
condition for the §16 projection step. -/
theorem section16_projectionPointEval_matches (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.A) :
    (section16InnerInstance input geom tupleD e_out).evalGraph.PointEvalMatches
      (section16InducedInnerCA input geom tupleD e_out CA)
      (section16ProjectionPointEval input geom tupleD e_out CA) a_in := by
  rfl

/-- A satisfied composed edge supplies Lemma 6.8's point-evaluation match for
the paper's `(a_out, ξ_out)` projection function `pe`. -/
theorem section16_projectionPointEvalAt_matches_edge (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    (e : section16ComposedEdge input geom tupleD)
    (hsat : (section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e) :
    (section16InnerInstance input geom tupleD e.1).evalGraph.PointEvalMatches
      (section16InducedInnerCA input geom tupleD e.1 CA)
      (fun a_in =>
        section16ProjectionPointEvalAt input geom tupleD CA
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
          (geom.readerOmega (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1))
          (geom.innerAEquiv (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
            a_in))
      ((section16InnerInstance input geom tupleD e.1).evalGraph.base.graph.left e.2) := by
  classical
  rcases e with ⟨e_out, e_in⟩
  unfold ComposableConstraintGraph.SatisfiesEdgeUnder ComposableConstraintGraph.SatisfiesEdge at hsat
  dsimp [section16ComposedGraph] at hsat
  have htree := hsat.1
  let tupleIn := section16QueriedPoints input geom tupleD
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)
  let a_in := (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in
  have hsatVertex :
      (section16ComposedGraph input geom tupleD).sat
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out,
          geom.innerAEquiv tupleIn a_in)
        (CA ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out,
          geom.innerAEquiv tupleIn a_in)) := by
    simpa [tupleIn, a_in, section16ComposedGraph] using htree
  unfold RightTuplePointEvaluationGraph.PointEvalMatches
  unfold section16ProjectionPointEvalAt
  simp [tupleIn, a_in, hsatVertex]
  apply geom.innerValueEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hleaf :=
    (Classical.choose_spec hsatVertex.2).2 (section16OuterEdgeIndex input geom tupleD e_out)
  have hindex :
      (geom.outEdges (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out))
          (section16OuterEdgeIndex input geom tupleD e_out) = ⟨e_out, rfl⟩ := by
    unfold section16OuterEdgeIndex
    exact Equiv.apply_symm_apply _ _
  unfold section16ComposedLeafPointEval section16OuterLeafAtIndex at hleaf
  rw [hindex] at hleaf
  convert hleaf using 1
  · simp [tupleIn, a_in, section16InducedInnerCA, section16InnerSigmaAAt,
      section16OuterEdgeIndex, section16InnerInstance, section16InnerInstanceAt]
  · simp [tupleIn, a_in]
    exact congrFun (congrArg Classical.choose (Subsingleton.elim _ _)) _

/-- The concrete inner-fiber agreement list is the uniform Prop-16.3 candidate
list for `(left e_out, label e_out)`, transported across the inner `A`-equiv. -/
theorem section16ProjectionCandidateList_fiber_eq (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge)
    (δ : ℝ) :
    pointAgreementList
        (fun a_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.A =>
          geom.innerPointAssoc
            (geom.innerAEquiv (section16QueriedPoints input geom tupleD
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
              a_in))
        (fun a_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.A =>
          section16ProjectionPointEvalAt input geom tupleD CA
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
            (geom.readerOmega (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out))
            (geom.innerAEquiv (section16QueriedPoints input geom tupleD
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
              a_in))
        (δ / input.numeric.inner.quality.listMax.bound δ)
      =
    section16ProjectionCandidateList input geom tupleD CA
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
      (geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out))
      δ := by
  classical
  let := geom.innerAFintype
  unfold section16ProjectionCandidateList
  exact pointAgreementList_comp_equiv
    (geom.innerAEquiv (section16QueriedPoints input geom tupleD
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)))
    geom.innerPointAssoc
    (section16ProjectionPointEvalAt input geom tupleD CA
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
      (geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out)))
    (δ / input.numeric.inner.quality.listMax.bound δ)

/-- The inner RM-RPR point association has the repetition-code distance required
by Lemma 6.8.  This specializes Lemma 6.8's paper observation that the point-side
code is a repetition of the decoded-domain code, using the `point_regular` field
of the inner point reader. -/
theorem section16_innerPointRepetitionDistance (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge) :
    PointRepetitionDistance
      (fun a : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.A =>
        (section16InnerInstance input geom tupleD e_out).evalGraph.point a)
      geom.innerCodeRelativeDistance := by
  classical
  exact pointRepetitionDistance_of_regular
    (fun a : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.A =>
      (section16InnerInstance input geom tupleD e_out).evalGraph.point a)
    ⟨(section16InnerInstance input geom tupleD e_out).evalGraph.pointMultiplicity,
      (section16InnerInstance input geom tupleD e_out).evalGraph.point_regular⟩
    geom.inner_code_relative_distance

/-- The uniform inner point associator has the same constant fibers as the
concrete inner RM-RPR instances. -/
theorem section16_innerPointAssoc_regular (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point)
    (p : input.numeric.inner.sourceDomain.Point) :
    letI := geom.innerAFintype
    Fintype.card {a : geom.innerA // geom.innerPointAssoc a = p} =
      input.numeric.inner.pointAssociationMultiplicity := by
  let := geom.innerAFintype
  let := geom.innerUniformData.innerAFintype
  have hbase := geom.innerUniformData.pointAssoc_regular tuple p
  rw [← hbase]
  exact Fintype.card_congr (Equiv.refl {a : geom.innerA // geom.innerPointAssoc a = p})

/-- The uniform inner point associator satisfies Lemma 6.8's repetition-distance
condition.  This is the `(a_out, ξ_out)`-keyed version needed by Proposition
16.3's candidate lists. -/
theorem section16_uniformInnerPointRepetitionDistance (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tuple : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point) :
    letI := geom.innerAFintype
    PointRepetitionDistance geom.innerPointAssoc geom.innerCodeRelativeDistance := by
  classical
  let := geom.innerAFintype
  exact pointRepetitionDistance_of_regular geom.innerPointAssoc
    ⟨input.numeric.inner.pointAssociationMultiplicity,
      section16_innerPointAssoc_regular input geom tuple⟩
    geom.inner_code_relative_distance

/-- The Prop-16.3 candidate list has the paper's length bound
`l'_in = floor((2/δ)·l_max,in(δ))`. -/
theorem section16ProjectionCandidateList_card_le (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (xi_out : input.outerTree.Omega)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) :
    (section16ProjectionCandidateList input geom tupleD CA a_out xi_out δ).card
      ≤ section16ProjectionListLen input δ := by
  classical
  let := geom.innerAFintype
  have hδ0 : 0 < δ := lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ
  have hLpos : 0 < input.numeric.inner.quality.listMax.bound δ :=
    input.numeric.inner.quality.listMax.positive δ hδ0 hδ1
  have hside :=
    section16_projectionSideCondition input geom hδ hδ1
  have hdist :
      PointRepetitionDistance geom.innerPointAssoc geom.innerCodeRelativeDistance :=
    section16_uniformInnerPointRepetitionDistance input geom
      (section16DefaultInnerTuple input geom)
  have hcard :
      (((section16ProjectionCandidateList input geom tupleD CA a_out xi_out δ).card : ℝ)
        ≤ (2 / δ) * input.numeric.inner.quality.listMax.bound δ) := by
    unfold section16ProjectionCandidateList
    exact pointAgreementList_card_le_two_over_delta_mul_lMax
      geom.innerPointAssoc
      (section16ProjectionPointEvalAt input geom tupleD CA a_out xi_out)
      hδ0 hLpos geom.innerCodeRelativeDistance_nonneg hside hdist
  unfold section16ProjectionListLen
  exact Nat.le_floor hcard

/-- **Prop 16.3 inner-edge reduction.**  If a composed edge is satisfied under
`CA, CB`, then its inner component is satisfied in the inner instance
`G_in^{b_out}` under the induced assignments `C_{A_in,e_out}` and
`C_{B_in,b_out}`.  This is the formal version of the paragraph before
Proposition 16.3 invokes Lemma 6.8. -/
theorem section16_composedSatisfiesEdge_innerSatisfies (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    (e : section16ComposedEdge input geom tupleD)
    (hsat : (section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e) :
    (section16InnerInstance input geom tupleD e.1).evalGraph.base.graph.SatisfiesEdgeUnder
      (section16InducedInnerCA input geom tupleD e.1 CA)
      (section16InducedInnerCBAt input geom tupleD CB
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
      e.2 := by
  classical
  rcases e with ⟨e_out, e_in⟩
  unfold ComposableConstraintGraph.SatisfiesEdgeUnder ComposableConstraintGraph.SatisfiesEdge at hsat
  unfold ComposableConstraintGraph.SatisfiesEdgeUnder ComposableConstraintGraph.SatisfiesEdge
  dsimp [section16ComposedGraph] at hsat
  unfold section16ComposedSat at hsat
  constructor
  · have hsatInner := hsat.1.1 (section16OuterEdgeIndex input geom tupleD e_out)
    have hindex :
        (geom.outEdges (geom.outerTuple tupleD)
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out))
            (section16OuterEdgeIndex input geom tupleD e_out) = ⟨e_out, rfl⟩ := by
      unfold section16OuterEdgeIndex
      exact Equiv.apply_symm_apply _ _
    rw [hindex] at hsatInner
    simpa [section16InnerSatAt, section16InducedInnerCA, section16InnerSigmaAAt,
      section16InnerInstance, section16InnerInstanceAt] using hsatInner
  · calc
      (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.proj
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)
          (section16InducedInnerCA input geom tupleD e_out CA
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in))
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)
          =
        geom.innerProj
          (geom.innerAEquiv (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in))
          (geom.innerSigmaAEquiv (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
            (section16InducedInnerCA input geom tupleD e_out CA
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)))
          (geom.innerLabelEquiv (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)) :=
          geom.innerProj_uniform
            (section16QueriedPoints input geom tupleD
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)
            (section16InducedInnerCA input geom tupleD e_out CA
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in))
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)
      _ = section16InducedInnerCBAt input geom tupleD CB
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in) := by
          simpa [section16InducedInnerCA, section16InducedInnerCBAt] using hsat.2

/-- The canonical inner list decoder output for `b_out` at confidence `δ`. -/
noncomputable def section16InnerMsgs (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B) :
    List input.numeric.inner.sourceDomain.Decoded :=
  ((section16InnerInstanceAt input geom tupleD b_out).listDecoding
    (section16InducedInnerCBAt input geom tupleD CB b_out)
    (by
      change (input.numeric.inner.instanceOf
          (section16QueriedPoints input geom tupleD b_out)).quality.deltaMin ≤ δ
      rw [input.numeric.inner.output_quality_eq (section16QueriedPoints input geom tupleD b_out)]
      exact section16_innerDeltaMin_le input hδ)
    hδ1).choose

theorem section16InnerMsgs_length_le (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B) :
    ((section16InnerMsgs input geom tupleD CB hδ hδ1 b_out).length : ℝ)
      ≤ input.numeric.inner.quality.listMax.bound δ := by
  have hspec :=
    ((section16InnerInstanceAt input geom tupleD b_out).listDecoding
      (section16InducedInnerCBAt input geom tupleD CB b_out)
      (by
        change (input.numeric.inner.instanceOf
            (section16QueriedPoints input geom tupleD b_out)).quality.deltaMin ≤ δ
        rw [input.numeric.inner.output_quality_eq (section16QueriedPoints input geom tupleD b_out)]
        exact section16_innerDeltaMin_le input hδ)
      hδ1).choose_spec.1
  change ((section16InnerMsgs input geom tupleD CB hδ hδ1 b_out).length : ℝ) ≤
      (input.numeric.inner.instanceOf
        (section16QueriedPoints input geom tupleD b_out)).quality.listMax.bound δ at hspec
  rw [input.numeric.inner.output_quality_eq (section16QueriedPoints input geom tupleD b_out)] at hspec
  exact hspec

/-- The real inner list decoder is short enough to be padded to the paper's
`l_in = floor(b₁/δ^b₂)` slots. -/
theorem section16InnerMsgs_length_le_indexLen (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B) :
    (section16InnerMsgs input geom tupleD CB hδ hδ1 b_out).length
      ≤ section16InnerListLen input δ := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ
  have hlen :=
    section16InnerMsgs_length_le input geom tupleD CB hδ hδ1 b_out
  have hpoly :
      input.numeric.inner.quality.listMax.bound δ
        ≤ input.numeric.b₁ / Real.rpow δ input.numeric.b₂ :=
    input.numeric.inner_list_bound δ hδ0 hδ1
  exact Nat.le_floor (le_trans hlen hpoly)

/-- The `i₀`-th padded inner message `f_{b_out,i₀}`. -/
def section16InnerMsgAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (i0 : ℕ) : input.numeric.inner.sourceDomain.Decoded :=
  (section16InnerMsgs input geom tupleD CB hδ hδ1 b_out).getD i0 dflt

/-- Membership in the inner list-decoder list is represented by one of
the paper's padded indices `i₀ ∈ [l_in]`. -/
theorem section16InnerMsgs_mem_bridge (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (f0 : input.numeric.inner.sourceDomain.Decoded)
    (hf0 : f0 ∈ section16InnerMsgs input geom tupleD CB hδ hδ1 b_out) :
    ∃ i0 ∈ List.range (section16InnerListLen input δ),
      section16InnerMsgAt input geom tupleD dflt CB hδ hδ1 b_out i0 = f0 := by
  classical
  set L := section16InnerMsgs input geom tupleD CB hδ hδ1 b_out with hL
  set i0 := L.idxOf f0 with hi0
  have hlt : i0 < L.length := List.idxOf_lt_length_iff.mpr (by simpa [hL] using hf0)
  refine ⟨i0, ?_, ?_⟩
  · rw [List.mem_range]
    have hlen := section16InnerMsgs_length_le_indexLen input geom tupleD CB hδ hδ1 b_out
    exact lt_of_lt_of_le hlt (by simpa [hL] using hlen)
  · unfold section16InnerMsgAt
    show L.getD i0 dflt = f0
    rw [List.getD_eq_getElem?_getD, hi0, List.getElem?_idxOf (by simpa [hL] using hf0)]
    rfl

/-- The `i₀`-th outer right assignment `C_{B_out,i₀}`. -/
def section16CBoutAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (i0 : ℕ) :
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B →
      input.numeric.outer.targetDomain.Decoded :=
  fun b_out =>
    geom.innerMsgToOuterTarget
      (section16InnerMsgAt input geom tupleD dflt CB hδ hδ1 b_out i0)

/-- Re-export the outer reader's list-decoding step at a specified confidence. -/
theorem section16_outerSoundnessStep (input : Section16CompositionInput)
    (tuple : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (CB : (input.numeric.outer.instanceOf tuple).evalGraph.graph.B →
      input.numeric.outer.targetDomain.Decoded)
    {δ : ℝ} (hd : (input.numeric.outer.instanceOf tuple).quality.deltaMin ≤ δ)
    (hd1 : δ < 1) :
    ∃ messages : List input.numeric.outer.sourceDomain.Decoded,
      (messages.length : ℝ) ≤
          (input.numeric.outer.instanceOf tuple).quality.listMax.bound δ ∧
        ∀ CA : (input.numeric.outer.instanceOf tuple).evalGraph.graph.A →
            (input.numeric.outer.instanceOf tuple).SigmaA.Decoded,
          @Probability.eventProb (input.numeric.outer.instanceOf tuple).evalGraph.graph.Edge
              (input.numeric.outer.instanceOf tuple).evalGraph.graph.fintypeEdge
            (fun e =>
              (input.numeric.outer.instanceOf tuple).evalGraph.graph.SatisfiesEdgeUnder CA CB e ∧
                ∀ f, f ∈ messages →
                  ¬ (input.numeric.outer.instanceOf tuple).evalGraph.EdgeReadsUnder CA CB e f)
            ≤ (input.numeric.outer.instanceOf tuple).soundnessConstant * δ :=
  (input.numeric.outer.instanceOf tuple).listDecoding CB hd hd1

/-- The composed message list: for each padded inner index `i₀`, run outer
list-decoding on `C_{B_out,i₀}` at `δ_out` and concatenate the outer lists. -/
noncomputable def section16ComposedMessages (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδout : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).quality.deltaMin
      ≤ section16OuterThreshold input δ)
    (hδout1 : section16OuterThreshold input δ < 1) :
    List geom.composedDomain.Decoded :=
  (List.range (section16InnerListLen input δ)).flatMap (fun i0 =>
    (section16_outerSoundnessStep input (geom.outerTuple tupleD)
      (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0) hδout hδout1).choose)

/-- Generic list-sum bound for a `range n`-indexed concatenation. -/
theorem section16_listSum_le (n : ℕ) (g : ℕ → ℕ) (B : ℝ)
    (hg : ∀ i, (g i : ℝ) ≤ B) :
    ((List.map g (List.range n)).sum : ℝ) ≤ n * B := by
  rw [Nat.cast_list_sum]
  have hlen : (List.map (fun a => ((g a : ℝ))) (List.range n)).length = n := by
    rw [List.length_map, List.length_range]
  have hmap : (List.map (Nat.cast : ℕ → ℝ) (List.map g (List.range n)))
      = List.map (fun a => ((g a : ℝ))) (List.range n) := by
    rw [List.map_map]; rfl
  rw [hmap]
  calc (List.map (fun a => ((g a : ℝ))) (List.range n)).sum
      ≤ (List.map (fun a => ((g a : ℝ))) (List.range n)).length • B := by
        apply List.sum_le_length_nsmul
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        exact hg i
    _ = (n : ℝ) * B := by rw [hlen, nsmul_eq_mul]

theorem section16ComposedMessages_length_le (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδout : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).quality.deltaMin
      ≤ section16OuterThreshold input δ)
    (hδout1 : section16OuterThreshold input δ < 1) :
    ((section16ComposedMessages input geom tupleD dflt CB hδ hδ1 hδout hδout1).length : ℝ)
      ≤ (section16ComposedQuality input).listMax.bound δ := by
  classical
  have hδ0 : 0 < δ := lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ
  have hqe := input.numeric.outer.output_quality_eq (geom.outerTuple tupleD)
  have hbound :
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).quality.listMax.bound
          (section16OuterThreshold input δ)
        = input.numeric.outer.quality.listMax.bound (section16OuterThreshold input δ) := by
    rw [hqe]
  rw [section16ComposedMessages, List.length_flatMap]
  have hpiece : ∀ i0,
      (((section16_outerSoundnessStep input (geom.outerTuple tupleD)
          (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0) hδout hδout1).choose).length : ℝ)
        ≤ input.numeric.outer.quality.listMax.bound (section16OuterThreshold input δ) := by
    intro i0
    have h := (section16_outerSoundnessStep input (geom.outerTuple tupleD)
        (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0) hδout hδout1).choose_spec.1
    exact le_of_le_of_eq h hbound
  calc ((List.map (fun i0 =>
            ((section16_outerSoundnessStep input (geom.outerTuple tupleD)
              (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0) hδout hδout1).choose).length)
          (List.range (section16InnerListLen input δ))).sum : ℝ)
      ≤ (section16InnerListLen input δ : ℝ)
          * input.numeric.outer.quality.listMax.bound (section16OuterThreshold input δ) :=
        section16_listSum_le _ _ _ hpiece
    _ ≤ (input.numeric.b₁ / Real.rpow δ input.numeric.b₂)
          * input.numeric.outer.quality.listMax.bound (section16OuterThreshold input δ) := by
        apply mul_le_mul_of_nonneg_right (section16InnerListLen_le input hδ0)
        exact le_of_lt (input.numeric.outer.quality.listMax.positive _
          (section16OuterThreshold_pos input hδ0) hδout1)
    _ = (section16ComposedQuality input).listMax.bound δ := by
        unfold section16ComposedQuality section16ComposedListMax lemma161ListMax
          section16OuterThreshold
        rfl

/-- The `Sigma.fst` fiber over an outer edge is the corresponding inner edge type. -/
def section16_fiberFstEquiv (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge) :
    {e : section16ComposedEdge input geom tupleD // e.1 = e_out} ≃
      (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge where
  toFun := fun x => x.2 ▸ x.1.2
  invFun := fun ein => ⟨⟨e_out, ein⟩, rfl⟩
  left_inv := by rintro ⟨⟨o, ein⟩, (rfl : o = e_out)⟩; rfl
  right_inv := by intro ein; rfl

/-- The `Sigma.fst` fiber over `e_out`, intersected with a bad event, is the
corresponding bad-event subtype of the inner edge fiber. -/
def section16_fiberFstBadEquiv (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (Bad : section16ComposedEdge input geom tupleD → Prop)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge) :
    {e : section16ComposedEdge input geom tupleD // e.1 = e_out ∧ Bad e} ≃
      {ein : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge //
        Bad ⟨e_out, ein⟩} where
  toFun := fun x => ⟨x.2.1 ▸ x.1.2, by
    obtain ⟨⟨o, ein⟩, ho, hbad⟩ := x
    cases ho
    exact hbad⟩
  invFun := fun y => ⟨⟨e_out, y.1⟩, rfl, y.2⟩
  left_inv := by rintro ⟨⟨o, ein⟩, (rfl : o = e_out), hbad⟩; rfl
  right_inv := by rintro ⟨ein, hbad⟩; rfl

/-- `eventProb` as a subtype-cardinality ratio. -/
private theorem section16_eventProb_eq_cardSubtype_div {Ω : Type*} [Fintype Ω]
    (E : Ω → Prop) [DecidablePred E] :
    Probability.eventProb E = (Fintype.card {ω : Ω // E ω} : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  let instSubOrig : Fintype {ω : Ω // E ω} := inferInstance
  have hcard : (Fintype.card {ω : Ω // E ω} : ℝ) =
      ((@Finset.filter Ω E (Classical.decPred E) Finset.univ).card : ℝ) := by
    let : DecidablePred E := Classical.decPred E
    let filt := @Finset.filter Ω E (Classical.decPred E) Finset.univ
    let instSubClassical : Fintype {ω : Ω // E ω} := inferInstance
    have horig_class : @Fintype.card {ω : Ω // E ω} instSubOrig =
        @Fintype.card {ω : Ω // E ω} instSubClassical := by
      exact Fintype.card_congr (Equiv.refl _)
    have hclass_filter : @Fintype.card {ω : Ω // E ω} instSubClassical = filt.card := by
      calc
        @Fintype.card {ω : Ω // E ω} instSubClassical
            = Fintype.card {ω : Ω // ω ∈ filt} := by
              refine Fintype.card_congr ?_
              exact
                { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                  invFun := fun y => ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
                  left_inv := by intro x; rfl
                  right_inv := by intro y; rfl }
        _ = filt.card := by exact Fintype.card_coe filt
    calc
      (Fintype.card {ω : Ω // E ω} : ℝ)
          = (@Fintype.card {ω : Ω // E ω} instSubOrig : ℝ) := rfl
      _ = (@Fintype.card {ω : Ω // E ω} instSubClassical : ℝ) := by
          exact_mod_cast horig_class
      _ = (filt.card : ℝ) := by exact_mod_cast hclass_filter
      _ = ((@Finset.filter Ω E (Classical.decPred E) Finset.univ).card : ℝ) := rfl
  calc
    Probability.eventProb E
        = ((@Finset.filter Ω E (Classical.decPred E) Finset.univ).card : ℝ) /
            (Fintype.card Ω : ℝ) := Probability.eventProb_eq_filter_card_div E
    _ = (Fintype.card {ω : Ω // E ω} : ℝ) / (Fintype.card Ω : ℝ) :=
        congrArg (fun x : ℝ => x / (Fintype.card Ω : ℝ)) hcard.symm

/-- Convert an `eventProb` bound on a finite type into the corresponding subtype
cardinality bound. -/
private theorem section16_cardSubtype_le_of_eventProb_le {Ω : Type*} [Fintype Ω]
    (E : Ω → Prop) [DecidablePred E] {C : ℝ}
    (h : Probability.eventProb E ≤ C) :
    (Fintype.card {ω : Ω // E ω} : ℝ) ≤ C * (Fintype.card Ω : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with hcard | hcard
  · have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp hcard
    have hsub : Fintype.card {ω : Ω // E ω} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ω => this.elim ω.1⟩
    rw [hsub, hcard]
    simp
  · have hcardR : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hcard
    rw [section16_eventProb_eq_cardSubtype_div, div_le_iff₀ hcardR] at h
    exact h

/-- A uniform per-outer-edge bound on the inner-fiber bad probability lifts to
the dependent composed edge distribution. -/
theorem section16_soundness_fiberReduction (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (Bad : section16ComposedEdge input geom tupleD → Prop) [DecidablePred Bad]
    {C : ℝ} (hC : 0 ≤ C)
    (hfiber : ∀ e_out,
      @Probability.eventProb (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge
        (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
        (fun e_in => Bad ⟨e_out, e_in⟩) ≤ C) :
    letI : ∀ e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge,
        Fintype (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge :=
      fun e_out => (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
    @Probability.eventProb (section16ComposedEdge input geom tupleD) inferInstance Bad ≤ C := by
  classical
  let : ∀ e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge,
      Fintype (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge :=
    fun e_out => (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
  refine Probability.eventProb_le_of_fiber_card_bound
    (f := fun e : section16ComposedEdge input geom tupleD => e.1) (E := Bad) hC
    (fun e_out => ?_)
  have hbad : Fintype.card
      {e : section16ComposedEdge input geom tupleD // e.1 = e_out ∧ Bad e}
      =
      Fintype.card {ein : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge //
        Bad ⟨e_out, ein⟩} :=
    Fintype.card_congr (section16_fiberFstBadEquiv input geom tupleD Bad e_out)
  have hfib : Fintype.card {e : section16ComposedEdge input geom tupleD // e.1 = e_out}
      =
      @Fintype.card (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge
        (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge :=
    Fintype.card_congr (section16_fiberFstEquiv input geom tupleD e_out)
  rw [hbad, hfib]
  exact section16_cardSubtype_le_of_eventProb_le
    (fun e_in => Bad ⟨e_out, e_in⟩) (hfiber e_out)

/-- An event depending only on the outer edge has composed probability at most
its outer-edge probability. -/
theorem section16_outerEventMarginal (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (P : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge → Prop)
    [DecidablePred P] :
    @Probability.eventProb (section16ComposedGraph input geom tupleD).Edge
        (section16ComposedGraph input geom tupleD).fintypeEdge
        (fun e => P e.1)
      ≤ Probability.eventProb P := by
  classical
  let : ∀ e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge,
      Fintype (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge :=
    fun e_out => (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
  refine Probability.eventProb_comp_le_of_fiber_card_const
    (f := fun e : section16ComposedEdge input geom tupleD => e.1) P
    (d := @Fintype.card geom.innerA geom.innerAFintype * input.numeric.inner.params.degLeft)
    (fun e_out => ?_)
  rw [Fintype.card_congr (section16_fiberFstEquiv input geom tupleD e_out)]
  rw [section16_innerEdgeCard input geom tupleD e_out]
  congr 1
  let := geom.innerAFintype
  exact Fintype.card_congr (geom.innerAEquiv
    (section16QueriedPoints input geom tupleD
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)))

/-- The per-`(i₀,j₀)` outer closure event used after Proposition 16.2. -/
def section16OuterClosureEvent (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδout : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).quality.deltaMin
      ≤ section16OuterThreshold input δ)
    (hδout1 : section16OuterThreshold input δ < 1)
    (i0 : ℕ)
    (CAout : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A →
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).SigmaA.Decoded)
    (e : section16ComposedEdge input geom tupleD) : Prop :=
  (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.SatisfiesEdgeUnder
      CAout (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0) e.1 ∧
    ∀ f, f ∈ (section16_outerSoundnessStep input (geom.outerTuple tupleD)
                (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0)
                hδout hδout1).choose →
      ¬ (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.EdgeReadsUnder
          CAout (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0) e.1 f

theorem section16_perOuterClosure_le (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδout : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).quality.deltaMin
      ≤ section16OuterThreshold input δ)
    (hδout1 : section16OuterThreshold input δ < 1)
    (i0 : ℕ)
    (CAout : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A →
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).SigmaA.Decoded) :
    @Probability.eventProb (section16ComposedGraph input geom tupleD).Edge
        (section16ComposedGraph input geom tupleD).fintypeEdge
      (section16OuterClosureEvent input geom tupleD dflt CB hδ hδ1 hδout hδout1 i0 CAout)
      ≤ (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).soundnessConstant *
          section16OuterThreshold input δ := by
  classical
  exact le_trans
    (section16_outerEventMarginal input geom tupleD
      (fun e_out =>
        (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            CAout (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0) e_out ∧
          ∀ f, f ∈ (section16_outerSoundnessStep input (geom.outerTuple tupleD)
                      (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0)
                      hδout hδout1).choose →
            ¬ (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.EdgeReadsUnder
                CAout (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0) e_out f))
    ((section16_outerSoundnessStep input (geom.outerTuple tupleD)
        (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0)
        hδout hδout1).choose_spec.2 CAout)

/-- The outer-closure union over the Prop-16.2 indices `(i₀,j₀)`, with the
ceiling slack absorbed into the explicit factor `2`. -/
theorem section16_VBound (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδout : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).quality.deltaMin
      ≤ section16OuterThreshold input δ)
    (hδout1 : section16OuterThreshold input δ < 1)
    (CAoutOf : ℕ →
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A →
        (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).SigmaA.Decoded) :
    @Probability.eventProb (section16ComposedGraph input geom tupleD).Edge
        (section16ComposedGraph input geom tupleD).fintypeEdge
      (fun e =>
        ∃ i0 ∈ List.range (section16InnerListLen input δ),
          ∃ j0 ∈ List.range (section16TargetOuterListLen input δ),
            section16OuterClosureEvent input geom tupleD dflt CB hδ hδ1 hδout hδout1
              i0 (CAoutOf j0) e)
      ≤ 2 * (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).soundnessConstant * δ := by
  classical
  let := (section16ComposedGraph input geom tupleD).fintypeEdge
  have hδ0 : 0 < δ := lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ
  have hSC0 : (0 : ℝ) ≤
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).soundnessConstant :=
    le_of_lt (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).soundnessConstant_pos
  have habs :
      ((section16InnerListLen input δ : ℝ) *
          (section16TargetOuterListLen input δ : ℝ)) *
        section16OuterThreshold input δ ≤ 2 * δ :=
    section16OuterThreshold_absorption input hδ0 hδ1
  have hpred :
      (fun e : (section16ComposedGraph input geom tupleD).Edge =>
        ∃ i0 ∈ List.range (section16InnerListLen input δ),
          ∃ j0 ∈ List.range (section16TargetOuterListLen input δ),
            section16OuterClosureEvent input geom tupleD dflt CB hδ hδ1 hδout hδout1
              i0 (CAoutOf j0) e)
        =
      (fun e : (section16ComposedGraph input geom tupleD).Edge =>
        ∃ ij : Fin (section16InnerListLen input δ) ×
            Fin (section16TargetOuterListLen input δ),
          section16OuterClosureEvent input geom tupleD dflt CB hδ hδ1 hδout hδout1
            ij.1.val (CAoutOf ij.2.val) e) := by
    funext e; apply propext; constructor
    · rintro ⟨i0, hi0, j0, hj0, hcl⟩
      exact ⟨(⟨i0, List.mem_range.mp hi0⟩, ⟨j0, List.mem_range.mp hj0⟩), hcl⟩
    · rintro ⟨⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩, hcl⟩
      exact ⟨i0, List.mem_range.mpr hi0, j0, List.mem_range.mpr hj0, hcl⟩
  rw [hpred]
  refine le_trans (Probability.eventProb_exists_le_sum
    (ι := Fin (section16InnerListLen input δ) ×
      Fin (section16TargetOuterListLen input δ))
    (E := fun ij (e : (section16ComposedGraph input geom tupleD).Edge) =>
      section16OuterClosureEvent input geom tupleD dflt CB hδ hδ1 hδout hδout1
        ij.1.val (CAoutOf ij.2.val) e)) ?_
  refine le_trans (Finset.sum_le_card_nsmul Finset.univ _
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).soundnessConstant *
      section16OuterThreshold input δ)
    (fun ij _ => section16_perOuterClosure_le input geom tupleD dflt CB hδ hδ1 hδout hδout1
      ij.1.val (CAoutOf ij.2.val))) ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  calc ((section16InnerListLen input δ * section16TargetOuterListLen input δ : ℕ) : ℝ) *
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).soundnessConstant *
          section16OuterThreshold input δ)
      = (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).soundnessConstant *
          (((section16InnerListLen input δ : ℝ) *
              (section16TargetOuterListLen input δ : ℝ)) *
            section16OuterThreshold input δ) := by
          norm_num [Nat.cast_mul]
          ring
    _ ≤ (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).soundnessConstant * (2 * δ) :=
        mul_le_mul_of_nonneg_left habs hSC0
    _ = 2 * (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).soundnessConstant * δ := by
        ring

/-- **The §16 read bridge**: if the inner edge reads the
`i₀`-th inner message and the outer edge reads an outer source message using the
corresponding `C_{B_out,i₀}`, then the composed right-reader edge reads that
same outer source message.  This is the soundness direction only; the converse is
not needed by the cover. -/
def Section16ReadBridge (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) : Prop :=
  ∀ (CA : (section16ComposedGraph input geom tupleD).A →
        (section16ComposedSigmaA input geom).Decoded)
    (e : section16ComposedEdge input geom tupleD)
    (i0 : ℕ) (fout : geom.composedDomain.Decoded)
    (CAout : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A →
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).SigmaA.Decoded),
    (section16InnerInstance input geom tupleD e.1).evalGraph.EdgeReadsUnder
      (section16InducedInnerCA input geom tupleD e.1 CA)
      (section16InducedInnerCBAt input geom tupleD CB
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
      e.2
      (section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0) →
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.EdgeReadsUnder
      CAout (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0) e.1 fout →
    (section16ComposedEvalGraph input geom tupleD).EdgeReadsUnder CA CB e fout

/-- **Proposition 16.3, projection-step output, in the form used by the
Prop-16.2 cover.**  For each fixed composed left assignment `CA`, it provides the
candidate lists `f_{a_out,ξ_out,*}` and a projection-failure event.  Outside that
event, a satisfied composed edge has an inner read belonging both to the padded
inner list for `b_out` and to the projection candidate list for `e_out`.

It is constructed from the paper's Prop 16.3 / Lemma 6.8 application
(`section16_projectionStep`), together with the composed tree-SAT
bridge that supplies the point-evaluation match.  The paper states the
probability bound for a fixed outer edge `e_out`; the global composed-edge
bound below is the averaged consequence used by Prop 16.2. -/
structure Section16Prop163ProjectionFamily (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) where
  /-- Candidate list for the outer `(a_out, ξ_out)` projection slot.  This is
  the paper's list `f_{a_out,ξ_out,1}, …, f_{a_out,ξ_out,l'_in}`. -/
  candidateAt :
    ((section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded) →
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A →
        input.outerTree.Omega →
        Finset input.numeric.inner.sourceDomain.Decoded
  /-- The candidate list has size at most `l'_in`. -/
  candidateAt_card_le :
    ∀ (CA : (section16ComposedGraph input geom tupleD).A →
        (section16ComposedSigmaA input geom).Decoded)
      (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
      (xi_out : input.outerTree.Omega),
      (candidateAt CA a_out xi_out).card ≤ section16ProjectionListLen input δ
  /-- The projection-step bad event. -/
  projectionFailure :
    ((section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded) →
      (section16ComposedGraph input geom tupleD).Edge → Prop
  /-- Prop 16.3 probability bound for the fixed outer edge `e_out` in the
  paper statement, with randomness only over the inner edge
  `e_in ∈ E_in^{b_out}`. -/
  projectionFailure_fiber_bound :
    ∀ (CA : (section16ComposedGraph input geom tupleD).A →
        (section16ComposedSigmaA input geom).Decoded)
      (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge),
      @Probability.eventProb
          (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge
          (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
        (fun e_in => projectionFailure CA ⟨e_out, e_in⟩)
        ≤ (geom.innerSoundnessConstant + 1) * δ
  /-- Global averaged consequence of Prop 16.3, used by the Prop-16.2 cover. -/
  projectionFailure_bound :
    ∀ CA : (section16ComposedGraph input geom tupleD).A →
        (section16ComposedSigmaA input geom).Decoded,
      @Probability.eventProb (section16ComposedGraph input geom tupleD).Edge
          (section16ComposedGraph input geom tupleD).fintypeEdge
        (projectionFailure CA)
        ≤ (geom.innerSoundnessConstant + 1) * δ
  /-- Outside the projection failure, a satisfied edge reads a padded inner-list
  message which is also one of the projection candidates for the outer slot. -/
  projection_good :
    ∀ (CA : (section16ComposedGraph input geom tupleD).A →
        (section16ComposedSigmaA input geom).Decoded)
      (e : section16ComposedEdge input geom tupleD),
      (section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e →
      ¬ projectionFailure CA e →
        ∃ i0 ∈ List.range (section16InnerListLen input δ),
          section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0
            ∈ candidateAt CA
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
              (geom.readerOmega (geom.outerTuple tupleD)
                ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1)) ∧
          (section16InnerInstance input geom tupleD e.1).evalGraph.EdgeReadsUnder
            (section16InducedInnerCA input geom tupleD e.1 CA)
            (section16InducedInnerCBAt input geom tupleD CB
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
            e.2
            (section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0)

/-- The explicit Prop-16.3 projection-failure event.  This is the event bounded
by applying Lemma 6.8 on each inner fiber: the inner edge is satisfied, the
paper's `pe` value matches the induced inner point evaluation, but no decoded
inner message lying in both the `b_out` list and the `(a_out, ξ_out)` projection
candidate list is read by the edge. -/
def section16ProjectionFailureEvent (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (e : section16ComposedEdge input geom tupleD) : Prop :=
  (section16InnerInstance input geom tupleD e.1).evalGraph.base.graph.SatisfiesEdgeUnder
    (section16InducedInnerCA input geom tupleD e.1 CA)
    (section16InducedInnerCBAt input geom tupleD CB
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
    e.2 ∧
  (section16InnerInstance input geom tupleD e.1).evalGraph.PointEvalMatches
    (section16InducedInnerCA input geom tupleD e.1 CA)
    (fun a_in =>
      section16ProjectionPointEvalAt input geom tupleD CA
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
        (geom.readerOmega (geom.outerTuple tupleD)
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1))
        (geom.innerAEquiv (section16QueriedPoints input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
          a_in))
    ((section16InnerInstance input geom tupleD e.1).evalGraph.base.graph.left e.2) ∧
  ∀ f,
    f ∈ section16InnerMsgs input geom tupleD CB hδ hδ1
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) →
    f ∈ section16ProjectionCandidateList input geom tupleD CA
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
      (geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1))
      δ →
    ¬ (section16InnerInstance input geom tupleD e.1).evalGraph.EdgeReadsUnder
      (section16InducedInnerCA input geom tupleD e.1 CA)
      (section16InducedInnerCBAt input geom tupleD CB
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
      e.2 f

/--
**Checked candidate** (proof of Proposition 16.4).  A composed left vertex
`a = (a_out,a_in)` checks a candidate `f` for an outer label `ξ_out` when some
outer edge out of `a_out` with label `ξ_out` and some inner edge from the
corresponding inner instance witness:

1. the candidate belongs to the Prop-16.3 list for `(a_out, ξ_out)`;
2. the inner edge reads `f` under `C_{A_in,e_out}` and `C_{B_in,b_out}`;
3. the composed edge is satisfied under `CA, CB`.
-/
def section16ChecksCandidateAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a : (section16ComposedGraph input geom tupleD).A)
    (xi_out : input.outerTree.Omega)
    (f : input.numeric.inner.sourceDomain.Decoded) : Prop :=
  f ∈ projection.candidateAt CA a.1 xi_out ∧
    ∃ e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge,
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out = a.1 ∧
      geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out)
          = xi_out ∧
      ∃ e_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge,
        geom.innerAEquiv (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)
          = a.2 ∧
        (section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB ⟨e_out, e_in⟩ ∧
        (section16InnerInstance input geom tupleD e_out).evalGraph.EdgeReadsUnder
          (section16InducedInnerCA input geom tupleD e_out CA)
          (section16InducedInnerCBAt input geom tupleD CB
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
          e_in f

/-- The set of checked candidates for a fixed composed vertex and outer label. -/
def section16CheckedCandidatesAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a : (section16ComposedGraph input geom tupleD).A)
    (xi_out : input.outerTree.Omega) : Finset input.numeric.inner.sourceDomain.Decoded :=
  by
    classical
    exact (projection.candidateAt CA a.1 xi_out).filter
      (fun f => section16ChecksCandidateAt input geom tupleD dflt CB hδ hδ1
        projection CA a xi_out f)

/-- A satisfied composed edge whose inner component reads a projection candidate
witnesses that its composed left vertex checked that candidate. -/
theorem section16ChecksCandidateAt_of_edge (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (e : section16ComposedEdge input geom tupleD)
    (f : input.numeric.inner.sourceDomain.Decoded)
    (hcandidate : f ∈ projection.candidateAt CA
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
      (geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1)))
    (hsat : (section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e)
    (hread :
      (section16InnerInstance input geom tupleD e.1).evalGraph.EdgeReadsUnder
        (section16InducedInnerCA input geom tupleD e.1 CA)
        (section16InducedInnerCBAt input geom tupleD CB
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
        e.2 f) :
    section16ChecksCandidateAt input geom tupleD dflt CB hδ hδ1 projection CA
      ((section16ComposedGraph input geom tupleD).left e)
      (geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1)) f := by
  unfold section16ChecksCandidateAt
  dsimp [section16ComposedGraph]
  exact ⟨hcandidate, e.1, rfl, rfl, e.2, rfl, hsat, hread⟩

/-- The edge witness above also inserts the read candidate into the finite set
of checked candidates for the edge's composed left vertex. -/
theorem section16CheckedCandidatesAt_mem_of_edge (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (e : section16ComposedEdge input geom tupleD)
    (f : input.numeric.inner.sourceDomain.Decoded)
    (hcandidate : f ∈ projection.candidateAt CA
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
      (geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1)))
    (hsat : (section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e)
    (hread :
      (section16InnerInstance input geom tupleD e.1).evalGraph.EdgeReadsUnder
        (section16InducedInnerCA input geom tupleD e.1 CA)
        (section16InducedInnerCBAt input geom tupleD CB
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
        e.2 f) :
    f ∈ section16CheckedCandidatesAt input geom tupleD dflt CB hδ hδ1 projection CA
      ((section16ComposedGraph input geom tupleD).left e)
      (geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1)) := by
  classical
  unfold section16CheckedCandidatesAt
  rw [Finset.mem_filter]
  exact ⟨hcandidate,
    section16ChecksCandidateAt_of_edge input geom tupleD dflt CB hδ hδ1 projection CA e f
      hcandidate hsat hread⟩

/-- A checked candidate witnesses that the fixed composed left vertex is
satisfying under `CA`.  This extracts the `sat_G(a,C_A(a))` part of the definition
from the edge witness in `section16ChecksCandidateAt`. -/
theorem section16ChecksCandidateAt_composedSat (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a : (section16ComposedGraph input geom tupleD).A)
    (xi_out : input.outerTree.Omega)
    (f : input.numeric.inner.sourceDomain.Decoded)
    (hchecked :
      section16ChecksCandidateAt input geom tupleD dflt CB hδ hδ1 projection CA a xi_out f) :
    (section16ComposedGraph input geom tupleD).sat a (CA a) := by
  classical
  unfold section16ChecksCandidateAt at hchecked
  rcases hchecked with ⟨_hfmem, e_out, hleft, _hlabel, e_in, hain, hsat, _hread⟩
  rcases a with ⟨a_out, a_in⟩
  dsimp at hleft hain
  subst a_out
  subst a_in
  unfold ComposableConstraintGraph.SatisfiesEdgeUnder
    ComposableConstraintGraph.SatisfiesEdge at hsat
  dsimp [section16ComposedGraph] at hsat
  simpa [section16ComposedGraph, section16QueriedPoints] using hsat.1

/-- Membership in the finite checked-candidate set also supplies the composed
left-vertex satisfaction witness. -/
theorem section16CheckedCandidatesAt_composedSat (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a : (section16ComposedGraph input geom tupleD).A)
    (xi_out : input.outerTree.Omega)
    (f : input.numeric.inner.sourceDomain.Decoded)
    (hmem :
      f ∈ section16CheckedCandidatesAt input geom tupleD dflt CB hδ hδ1 projection CA
        a xi_out) :
    (section16ComposedGraph input geom tupleD).sat a (CA a) := by
  classical
  unfold section16CheckedCandidatesAt at hmem
  exact section16ChecksCandidateAt_composedSat input geom tupleD dflt CB hδ hδ1
    projection CA a xi_out f (Finset.mem_filter.mp hmem).2

/-- A checked candidate is compatible with the common node assignment from the
composed tree-SAT witness of its left vertex.  This is the paper's observation that
all assignments checked by the same vertex agree with one
assignment to the inner nodes of `T_{a_out}`. -/
theorem section16ChecksCandidateAt_value_eq_node (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a : (section16ComposedGraph input geom tupleD).A)
    (xi_out : input.outerTree.Omega)
    (f : input.numeric.inner.sourceDomain.Decoded)
    (nodeVal : (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).Node →
      input.numeric.outer.targetDomain.Value)
    (hpath : ∀ (i_out : Fin input.numeric.outer.params.degLeft) (xi_in : geom.innerOmega)
        (h : Fin input.numeric.outer.params.depth),
      section16ComposedPathEval input geom tupleD a (CA a) i_out xi_in h =
        nodeVal (section16TreeNodeAt input (geom.outerTuple tupleD) a.1
          (section16OuterLeafAtIndex input geom tupleD a.1 i_out) h))
    (hchecked :
      section16ChecksCandidateAt input geom tupleD dflt CB hδ hδ1 projection CA a xi_out f)
    (h : Fin input.numeric.outer.params.depth) :
    geom.innerValueEquiv
        (f.1 (geom.innerSourceEquiv.symm
          (input.outerTree.pointSpec (geom.outerTuple tupleD) a.1
            (geom.omegaToLeaf (geom.outerTuple tupleD) a.1 xi_out) h))) =
      nodeVal (section16TreeNodeAt input (geom.outerTuple tupleD) a.1
        (geom.omegaToLeaf (geom.outerTuple tupleD) a.1 xi_out) h) := by
  classical
  unfold section16ChecksCandidateAt at hchecked
  rcases hchecked with ⟨_hfmem, e_out, hleft, hlabel, e_in, hain, hsat, hread⟩
  rcases a with ⟨a_out, a_in⟩
  dsimp at hleft hain
  subst a_out
  subst a_in
  let tupleIn := section16QueriedPoints input geom tupleD
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)
  let slot := section16EdgeSlot input (geom.edgePathSlot (geom.outerTuple tupleD) e_out h)
  have hpath' := hpath (section16OuterEdgeIndex input geom tupleD e_out)
    (geom.innerLabelEquiv tupleIn
      ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)) h
  have hindex :
      (geom.outEdges (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out))
          (section16OuterEdgeIndex input geom tupleD e_out) = ⟨e_out, rfl⟩ := by
    unfold section16OuterEdgeIndex
    exact Equiv.apply_symm_apply _ _
  unfold section16ComposedPathEval section16OuterLeafAtIndex at hpath'
  rw [hindex] at hpath'
  have hslotEval :
      geom.innerEvalAtSlot tupleIn
          (geom.innerProj
            (geom.innerAEquiv tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in))
            (section16RestrictSigmaA input geom
              (CA ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out,
                geom.innerAEquiv tupleIn
                  ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)))
              (section16OuterEdgeIndex input geom tupleD e_out))
            (geom.innerLabelEquiv tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)))
          slot =
        f.1 (geom.innerSourceEquiv.symm
          (input.outerTree.pointSpec (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
            (geom.omegaToLeaf (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
              xi_out)
            h)) := by
    calc
      geom.innerEvalAtSlot tupleIn
          (geom.innerProj
            (geom.innerAEquiv tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in))
            (section16RestrictSigmaA input geom
              (CA ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out,
                geom.innerAEquiv tupleIn
                  ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)))
              (section16OuterEdgeIndex input geom tupleD e_out))
            (geom.innerLabelEquiv tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)))
          slot
          =
        (section16InnerInstance input geom tupleD e_out).evalGraph.base.eval
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in)
          (geom.innerProj
            (geom.innerAEquiv tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in))
            (section16RestrictSigmaA input geom
              (CA ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out,
                geom.innerAEquiv tupleIn
                  ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)))
              (section16OuterEdgeIndex input geom tupleD e_out))
            (geom.innerLabelEquiv tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)))
          slot := by
            exact geom.innerEvalAtSlot_eq tupleIn
              ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in)
              _ slot
      _ =
        (section16InnerInstance input geom tupleD e_out).evalGraph.base.eval
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in)
          (section16InducedInnerCBAt input geom tupleD CB
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in))
          slot := by
            unfold ComposableConstraintGraph.SatisfiesEdgeUnder
              ComposableConstraintGraph.SatisfiesEdge at hsat
            dsimp [section16ComposedGraph] at hsat
            rw [hsat.2]
            simp [section16InducedInnerCBAt]
      _ =
        f.1 (tupleIn
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.tupleIndex
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in))
          slot) := by
            unfold RightTuplePointEvaluationGraph.EdgeReadsUnder
              RightTuplePointEvaluationGraph.EdgeReads at hread
            exact hread.1 slot
      _ =
        f.1 (geom.innerSourceEquiv.symm
          (input.outerTree.pointSpec (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
            (geom.omegaToLeaf (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
              xi_out)
            h)) := by
            simp [tupleIn, section16QueriedPoints, slot, section16EdgeSlot,
              geom.edgeQueriedPoint_spec, hlabel]
  rw [← hslotEval]
  simpa [section16TreeNodeAt, hlabel] using hpath'

/-- Any functional selection of checked candidates can be completed to a
satisfying outer left label whose projections are exactly the selected messages.
This is the local completion step used inside the greedy construction of
Proposition 16.4. -/
theorem section16CheckedSelection_outerCompletion (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a : (section16ComposedGraph input geom tupleD).A)
    (Selected : input.outerTree.Omega → input.numeric.inner.sourceDomain.Decoded → Prop)
    (hfun : ∀ xi_out f g, Selected xi_out f → Selected xi_out g → f = g)
    (hsub : ∀ xi_out f, Selected xi_out f →
      f ∈ section16CheckedCandidatesAt input geom tupleD dflt CB hδ hδ1 projection CA
        a xi_out) :
    ∃ σ : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).SigmaA.Decoded,
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.sat a.1 σ ∧
        ∀ ξ f, Selected (geom.readerOmega (geom.outerTuple tupleD) ξ) f →
          (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.proj
            a.1 σ ξ = geom.innerMsgToOuterTarget f := by
  classical
  refine geom.outerPartialCompletion (geom.outerTuple tupleD) a.1 Selected hfun ?_
  intro hex
  rcases hex with ⟨xi0, f0, hsel0⟩
  have hsatA := section16CheckedCandidatesAt_composedSat input geom tupleD dflt CB hδ hδ1
    projection CA a xi0 f0 (hsub xi0 f0 hsel0)
  change section16ComposedSat input geom tupleD a (CA a) at hsatA
  obtain ⟨_hinner, nodeVal, hpathRaw, _hleaf⟩ := hsatA
  refine ⟨nodeVal, ?_⟩
  intro xi_out f hsel h
  have hmem := hsub xi_out f hsel
  unfold section16CheckedCandidatesAt at hmem
  have hchecked :=
    (Finset.mem_filter.mp hmem).2
  refine section16ChecksCandidateAt_value_eq_node input geom tupleD dflt CB hδ hδ1
    projection CA a xi_out f nodeVal ?_ hchecked h
  intro i_out xi_in h'
  simpa [section16TreeNodeAt] using hpathRaw i_out xi_in h'

/-- Checked candidates are a subset of the Prop-16.3 candidate list. -/
theorem section16CheckedCandidatesAt_subset (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a : (section16ComposedGraph input geom tupleD).A)
    (xi_out : input.outerTree.Omega) :
    section16CheckedCandidatesAt input geom tupleD dflt CB hδ hδ1 projection CA a xi_out
      ⊆ projection.candidateAt CA a.1 xi_out := by
  classical
  intro f hf
  unfold section16CheckedCandidatesAt at hf
  exact (Finset.mem_filter.mp hf).1

/-- The checked-candidate set inherits the Prop-16.3 `l'_in` size bound. -/
theorem section16CheckedCandidatesAt_card_le (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a : (section16ComposedGraph input geom tupleD).A)
    (xi_out : input.outerTree.Omega) :
    (section16CheckedCandidatesAt input geom tupleD dflt CB hδ hδ1 projection CA a xi_out).card
      ≤ section16ProjectionListLen input δ :=
  le_trans (Finset.card_le_card
    (section16CheckedCandidatesAt_subset input geom tupleD dflt CB hδ hδ1 projection CA a xi_out))
    (projection.candidateAt_card_le CA a.1 xi_out)

/-- The Prop-16.3 candidate list obeys the real potential budget
`|L_{ξ_out}| ≤ δ · l_in*`, the inequality used in the Prop-16.4 greedy halting
argument. -/
theorem section16CandidateAt_card_le_delta_targetOuterListLen
    (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (xi_out : input.outerTree.Omega) :
    ((projection.candidateAt CA a_out xi_out).card : ℝ) ≤
      δ * (section16TargetOuterListLen input δ : ℝ) := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ
  have hcard :
      ((projection.candidateAt CA a_out xi_out).card : ℝ) ≤
        (section16ProjectionListLen input δ : ℝ) := by
    exact_mod_cast projection.candidateAt_card_le CA a_out xi_out
  exact le_trans hcard
    (section16ProjectionListLen_le_delta_targetOuterListLen input hδ0 hδ1)

/-- The checked-candidate set also obeys the real potential budget
`≤ δ · l_in*`, since it is a subset of the Prop-16.3 candidate list. -/
theorem section16CheckedCandidatesAt_card_le_delta_targetOuterListLen
    (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a : (section16ComposedGraph input geom tupleD).A)
    (xi_out : input.outerTree.Omega) :
    ((section16CheckedCandidatesAt input geom tupleD dflt CB hδ hδ1 projection CA a xi_out).card : ℝ)
      ≤ δ * (section16TargetOuterListLen input δ : ℝ) := by
  have hcard :
      ((section16CheckedCandidatesAt input geom tupleD dflt CB hδ hδ1 projection CA a xi_out).card :
          ℝ) ≤
        ((projection.candidateAt CA a.1 xi_out).card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (section16CheckedCandidatesAt_subset input geom tupleD dflt CB hδ hδ1 projection CA a xi_out)
  exact le_trans hcard
    (section16CandidateAt_card_le_delta_targetOuterListLen input geom tupleD dflt CB hδ hδ1
      projection CA a.1 xi_out)

/-- The Prop-16.4(b) sample space for a fixed outer left vertex `a_out`: first
choose an outgoing outer edge from `a_out`, then choose an edge in the
corresponding inner instance `G_in^{b_out}`. -/
abbrev section16ComposedEdgesOutOf (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A) :
    Type :=
  Σ e_out : {e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge //
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out = a_out},
    (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge

/-- Finiteness of the fixed-`a_out` Prop-16.4(b) sample space. -/
@[reducible]
noncomputable def section16ComposedEdgesOutOfFintype (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A) :
    Fintype (section16ComposedEdgesOutOf input geom tupleD a_out) := by
  classical
  let Gout := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph
  letI := Gout.graph.fintypeEdge
  letI := Gout.graph.decEqA
  letI : ∀ e_out : {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out},
      Fintype (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge :=
    fun e_out => (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.fintypeEdge
  infer_instance

/-- The outer label `ξ_out` read by an element of the fixed-`a_out` Prop-16.4(b)
sample space. -/
def section16OutOfLabel (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (e : section16ComposedEdgesOutOf input geom tupleD a_out) :
    input.outerTree.Omega :=
  geom.readerOmega (geom.outerTuple tupleD)
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1.1)

/-- The inner left vertex `a_in` read by an element of the fixed-`a_out`
Prop-16.4(b) sample space, transported to the uniform inner carrier. -/
def section16OutOfInnerLeft (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (e : section16ComposedEdgesOutOf input geom tupleD a_out) :
    geom.innerA :=
  geom.innerAEquiv
    (section16QueriedPoints input geom tupleD
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1.1))
    ((section16InnerInstance input geom tupleD e.1.1).evalGraph.base.graph.left e.2)

/-- The joint `(ξ_out,a_in)` marginal read by an element of the fixed-`a_out`
Prop-16.4(b) sample space. -/
def section16OutOfLabelInnerLeft (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (e : section16ComposedEdgesOutOf input geom tupleD a_out) :
    input.outerTree.Omega × geom.innerA :=
  (section16OutOfLabel input geom tupleD a_out e,
    section16OutOfInnerLeft input geom tupleD a_out e)

/-- The inner edge count is uniform across the outer edge after transporting the
inner left-vertex set to the uniform `A_in`. -/
theorem section16_innerEdgeCard_uniform (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge) :
    @Fintype.card (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge
        (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
      = @Fintype.card geom.innerA geom.innerAFintype * input.numeric.inner.params.degLeft := by
  rw [section16_innerEdgeCard input geom tupleD e_out]
  congr 1
  exact @Fintype.card_congr
    (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.A geom.innerA
    (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeA
    geom.innerAFintype
    (geom.innerAEquiv (section16QueriedPoints input geom tupleD
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)))

/-- For a fixed outer edge, the inner left vertex is uniformly distributed on
the uniform `A_in` carrier: every `a_in` has exactly `degleft_in` inner edges. -/
theorem section16_innerLeftFiber_card_uniform (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge)
    (a_in : geom.innerA) :
    @Fintype.card
      {e_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge //
        geom.innerAEquiv
            (section16QueriedPoints input geom tupleD
              ((input.numeric.outer.instanceOf
                (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)
          = a_in}
      (by
        classical
        letI := geom.innerADecEq
        exact inferInstance)
      = input.numeric.inner.params.degLeft := by
  classical
  let := geom.innerADecEq
  let tupleIn := section16QueriedPoints input geom tupleD
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)
  let E :
      {e_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge //
        geom.innerAEquiv tupleIn
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)
          = a_in}
        ≃
      {e_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge //
        (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in =
          (geom.innerAEquiv tupleIn).symm a_in} :=
    Equiv.subtypeEquivRight (fun e_in =>
      (Equiv.eq_symm_apply (geom.innerAEquiv tupleIn)).symm)
  rw [Fintype.card_congr E]
  have h := input.numeric.inner.output_leftDegree_eq tupleIn ((geom.innerAEquiv tupleIn).symm a_in)
  rw [ComposableConstraintGraph.leftDegreeAt, ← Nat.card_eq_fintype_card] at h
  rw [← Nat.card_eq_fintype_card]
  exact h

/-- Fixed-label fiber cardinality for the Prop-16.4(b) sample space: for a
fixed `a_out` and `ξ_out`, the number of samples with that label is the
outer label multiplicity times the constant inner edge count. -/
theorem section16_outOfLabelFiber_card (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (xi_out : input.outerTree.Omega) :
    Fintype.card
      {e : section16ComposedEdgesOutOf input geom tupleD a_out //
        section16OutOfLabel input geom tupleD a_out e = xi_out}
      =
      geom.outLabelMultiplicity *
        (@Fintype.card geom.innerA geom.innerAFintype * input.numeric.inner.params.degLeft) := by
  classical
  let Gout := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph
  let p : {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out} → Prop :=
    fun e_out => geom.readerOmega (geom.outerTuple tupleD) (Gout.graph.label e_out.1) = xi_out
  let : ∀ e_out : {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out},
      Fintype (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge :=
    fun e_out => (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.fintypeEdge
  let E :
      {e : section16ComposedEdgesOutOf input geom tupleD a_out //
        section16OutOfLabel input geom tupleD a_out e = xi_out} ≃
      {e : (Σ e_out : {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out},
          (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge) //
        p e.1 ∧ True} :=
    { toFun := fun e => ⟨e.1, by
        exact ⟨e.2, True.intro⟩⟩
      invFun := fun e => ⟨e.1, e.2.1⟩
      left_inv := by rintro ⟨⟨e_out, e_in⟩, h⟩; rfl
      right_inv := by rintro ⟨⟨e_out, e_in⟩, h, _⟩; rfl }
  calc
    Fintype.card
        {e : section16ComposedEdgesOutOf input geom tupleD a_out //
          section16OutOfLabel input geom tupleD a_out e = xi_out}
        =
      Fintype.card
        {e : (Σ e_out : {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out},
            (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge) //
          p e.1 ∧ True} := Fintype.card_congr E
    _ =
      ∑ e_out ∈ Finset.univ.filter p,
        Fintype.card
          {e_in : (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge //
            True} := by
          exact card_sigmaSubtype_and
            (α := {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out})
            (β := fun e_out =>
              (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge)
            p (fun _ _ => True)
    _ =
      ∑ e_out ∈ Finset.univ.filter p,
        (@Fintype.card geom.innerA geom.innerAFintype * input.numeric.inner.params.degLeft) := by
          refine Finset.sum_congr rfl ?_
          intro e_out _
          rw [Fintype.card_subtype_true]
          exact section16_innerEdgeCard_uniform input geom tupleD e_out.1
    _ =
      (Finset.univ.filter p).card *
        (@Fintype.card geom.innerA geom.innerAFintype * input.numeric.inner.params.degLeft) := by
          simp [Finset.sum_const]
    _ =
      geom.outLabelMultiplicity *
        (@Fintype.card geom.innerA geom.innerAFintype * input.numeric.inner.params.degLeft) := by
          congr 1
          have hlabel := geom.outLabelFiber_card (geom.outerTuple tupleD) a_out xi_out
          have hfilter :
              (Finset.univ.filter p).card =
                Fintype.card {e_out : {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out} //
                  p e_out} := by
            rw [Fintype.card_subtype]
          rw [hfilter]
          exact hlabel

/-- The label marginal of the fixed-`a_out` Prop-16.4(b) sample space is bounded
by the uniform probability over `Ω_out`.  This is the formal counting step
behind the paper sentence that every `ξ_out` labels the same number of outgoing
edges from `a_out`. -/
theorem section16_outOfLabel_eventProb_le (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (P : input.outerTree.Omega → Prop) [DecidablePred P] :
    @Probability.eventProb (section16ComposedEdgesOutOf input geom tupleD a_out)
        (section16ComposedEdgesOutOfFintype input geom tupleD a_out)
      (fun e => P (section16OutOfLabel input geom tupleD a_out e))
      ≤ @Probability.eventProb input.outerTree.Omega input.outerTree.omegaFintype P := by
  classical
  let := input.outerTree.omegaFintype
  let := input.outerTree.omegaDecEq
  exact Probability.eventProb_comp_le_of_fiber_card_const
    (f := section16OutOfLabel input geom tupleD a_out)
    (P := P)
    (d := geom.outLabelMultiplicity *
      (@Fintype.card geom.innerA geom.innerAFintype * input.numeric.inner.params.degLeft))
    (section16_outOfLabelFiber_card input geom tupleD a_out)

/-- Fixed joint `(ξ_out,a_in)` fiber cardinality for the Prop-16.4(b) sample
space.  This is the paper's counting fact behind the halt-to-probability step:
for a fixed `a_out`, a fixed outer label, and a fixed inner-left vertex, the
sample count is `outLabelMultiplicity * degleft_in`. -/
theorem section16_outOfLabelInnerLeftFiber_card (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (x : input.outerTree.Omega × geom.innerA) :
    @Fintype.card
      {e : section16ComposedEdgesOutOf input geom tupleD a_out //
        section16OutOfLabelInnerLeft input geom tupleD a_out e = x}
      (by
        classical
        letI := input.outerTree.omegaDecEq
        letI := geom.innerADecEq
        exact inferInstance)
      =
      geom.outLabelMultiplicity * input.numeric.inner.params.degLeft := by
  classical
  let := input.outerTree.omegaDecEq
  let := geom.innerADecEq
  let Gout := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph
  let p : {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out} → Prop :=
    fun e_out => geom.readerOmega (geom.outerTuple tupleD) (Gout.graph.label e_out.1) = x.1
  let q :
      (e_out : {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out}) →
        (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge → Prop :=
    fun e_out e_in =>
      geom.innerAEquiv
          (section16QueriedPoints input geom tupleD (Gout.graph.right e_out.1))
          ((section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.left e_in)
        = x.2
  let : ∀ e_out : {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out},
      Fintype (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge :=
    fun e_out => (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.fintypeEdge
  let E :
      {e : section16ComposedEdgesOutOf input geom tupleD a_out //
        section16OutOfLabelInnerLeft input geom tupleD a_out e = x} ≃
      {e : (Σ e_out : {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out},
          (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge) //
        p e.1 ∧ q e.1 e.2} :=
    { toFun := fun e => ⟨e.1, by
        exact ⟨congrArg Prod.fst e.2, congrArg Prod.snd e.2⟩⟩
      invFun := fun e => ⟨e.1, by
        exact Prod.ext e.2.1 e.2.2⟩
      left_inv := by rintro ⟨⟨e_out, e_in⟩, h⟩; rfl
      right_inv := by rintro ⟨⟨e_out, e_in⟩, hp, hq⟩; rfl }
  calc
    Fintype.card
        {e : section16ComposedEdgesOutOf input geom tupleD a_out //
          section16OutOfLabelInnerLeft input geom tupleD a_out e = x}
        =
      Fintype.card
        {e : (Σ e_out : {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out},
            (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge) //
          p e.1 ∧ q e.1 e.2} := Fintype.card_congr E
    _ =
      ∑ e_out ∈ Finset.univ.filter p,
        Fintype.card
          {e_in : (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge //
            q e_out e_in} := by
          exact card_sigmaSubtype_and
            (α := {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out})
            (β := fun e_out =>
              (section16InnerInstance input geom tupleD e_out.1).evalGraph.base.graph.Edge)
            p q
    _ =
      ∑ e_out ∈ Finset.univ.filter p, input.numeric.inner.params.degLeft := by
          refine Finset.sum_congr rfl ?_
          intro e_out _
          exact section16_innerLeftFiber_card_uniform input geom tupleD e_out.1 x.2
    _ =
      (Finset.univ.filter p).card * input.numeric.inner.params.degLeft := by
          simp [Finset.sum_const]
    _ =
      geom.outLabelMultiplicity * input.numeric.inner.params.degLeft := by
          congr 1
          have hlabel := geom.outLabelFiber_card (geom.outerTuple tupleD) a_out x.1
          have hfilter :
              (Finset.univ.filter p).card =
                Fintype.card {e_out : {e_out : Gout.graph.Edge // Gout.graph.left e_out = a_out} //
                  p e_out} := by
            rw [Fintype.card_subtype]
          rw [hfilter]
          exact hlabel

/-- The joint `(ξ_out,a_in)` marginal of the fixed-`a_out` Prop-16.4(b) sample
space is bounded by the uniform probability over `Ω_out × A_in`. -/
theorem section16_outOfLabelInnerLeft_eventProb_le (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (P : input.outerTree.Omega × geom.innerA → Prop) [DecidablePred P] :
    @Probability.eventProb (section16ComposedEdgesOutOf input geom tupleD a_out)
        (section16ComposedEdgesOutOfFintype input geom tupleD a_out)
      (fun e => P (section16OutOfLabelInnerLeft input geom tupleD a_out e))
      ≤ @Probability.eventProb (input.outerTree.Omega × geom.innerA)
          (by
            classical
            letI := input.outerTree.omegaFintype
            letI := geom.innerAFintype
            exact inferInstance)
          P := by
  classical
  let := input.outerTree.omegaFintype
  let := input.outerTree.omegaDecEq
  let := geom.innerAFintype
  let := geom.innerADecEq
  exact Probability.eventProb_comp_le_of_fiber_card_const
    (f := section16OutOfLabelInnerLeft input geom tupleD a_out)
    (P := P)
    (d := geom.outLabelMultiplicity * input.numeric.inner.params.degLeft)
    (section16_outOfLabelInnerLeftFiber_card input geom tupleD a_out)

/-- Product averaging over `Ω_out × A_in`: if every fixed-`a_in` label fiber has
event probability at most `δ`, then the whole product event has probability at
most `δ`.  The explicit `0 ≤ δ` hypothesis handles the degenerate empty
`A_in` case without a nonemptiness hypothesis. -/
theorem section16_labelInnerProduct_eventProb_le_of_labelFibers
    (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (P : input.outerTree.Omega × geom.innerA → Prop) [DecidablePred P]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hP : ∀ a_in : geom.innerA,
      @Probability.eventProb input.outerTree.Omega input.outerTree.omegaFintype
        (fun xi_out => P (xi_out, a_in)) ≤ δ) :
    @Probability.eventProb (input.outerTree.Omega × geom.innerA)
      (by
        classical
        letI := input.outerTree.omegaFintype
        letI := geom.innerAFintype
        exact inferInstance)
      P ≤ δ := by
  classical
  let := input.outerTree.omegaFintype
  let := geom.innerAFintype
  by_cases hnonempty : Nonempty geom.innerA
  · let : Nonempty geom.innerA := hnonempty
    exact Probability.eventProb_prod_le_of_left_fiber_bound
      (A := input.outerTree.Omega) (B := geom.innerA) P hP
  · have : IsEmpty geom.innerA := not_nonempty_iff.mp hnonempty
    have hzero :
        @Probability.eventProb (input.outerTree.Omega × geom.innerA)
          (by
            letI := input.outerTree.omegaFintype
            letI := geom.innerAFintype
            exact inferInstance)
          P = 0 := by
      simp [Probability.eventProb, Probability.avg]
    rw [hzero]
    exact hδ

/-- Fixed-`a_out` halt-to-probability marginal for Proposition 16.4: once every
inner-left vertex sees at most a `δ` fraction of bad labels, the corresponding
bad event over the composed-edge sample is also at most `δ`. -/
theorem section16_outOfLabelInnerLeft_eventProb_le_of_labelFibers
    (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (P : input.outerTree.Omega × geom.innerA → Prop) [DecidablePred P]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hP : ∀ a_in : geom.innerA,
      @Probability.eventProb input.outerTree.Omega input.outerTree.omegaFintype
        (fun xi_out => P (xi_out, a_in)) ≤ δ) :
    @Probability.eventProb (section16ComposedEdgesOutOf input geom tupleD a_out)
        (section16ComposedEdgesOutOfFintype input geom tupleD a_out)
      (fun e => P (section16OutOfLabelInnerLeft input geom tupleD a_out e))
      ≤ δ := by
  exact le_trans
    (section16_outOfLabelInnerLeft_eventProb_le input geom tupleD a_out P)
    (section16_labelInnerProduct_eventProb_le_of_labelFibers input geom P hδ hP)

/-! #### Generic finite greedy step for Proposition 16.4 -/

/-- A decoded message is already covered before greedy slot `j` if one of the
previous slots selected it for the same outer label. -/
def section16GreedyCovered {Ω D : Type*}
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (xi : Ω) (f : D) : Prop :=
  ∃ k ∈ Finset.range j, selected k xi f

/-- The currently uncovered candidates for one label. -/
noncomputable def section16GreedyUncovered {Ω D : Type*}
    (candidate : Ω → Finset D) (selected : ℕ → Ω → D → Prop)
    (j : ℕ) (xi : Ω) : Finset D := by
  classical
  exact (candidate xi).filter (fun f => ¬ section16GreedyCovered selected j xi f)

/-- A vertex is active at a label if it checks at least one currently uncovered
candidate for that label. -/
def section16GreedyActiveAt {Ω A D : Type*}
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (a : A) (xi : Ω) : Prop :=
  ∃ f ∈ section16GreedyUncovered candidate selected j xi, checks a xi f

/-- The paper's Step 3 choice for one greedy slot: for every active label, pick
one uncovered checked candidate; for inactive labels, leave this slot empty. -/
noncomputable def section16GreedyStepChoice {Ω A D : Type*}
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (a : A) (xi : Ω) : Option D := by
  classical
  exact if h : section16GreedyActiveAt candidate checks selected j a xi then
    some (Classical.choose h)
  else
    none

/-- Relational form of `section16GreedyStepChoice`, matching the `selected`
field of `Section16GreedyCover`. -/
def section16GreedyStepSelected {Ω A D : Type*}
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (a : A) (xi : Ω) (f : D) : Prop :=
  section16GreedyStepChoice candidate checks selected j a xi = some f

/-- The finite set left after adding one greedy slot for the chosen vertex. -/
noncomputable def section16GreedyAfterStepUncovered {Ω A D : Type*}
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (a : A) (xi : Ω) :
    Finset D := by
  classical
  exact (section16GreedyUncovered candidate selected j xi).filter
    (fun f => ¬ section16GreedyStepSelected candidate checks selected j a xi f)

/-- The one-slot selection is functional in the outer label. -/
theorem section16GreedyStepSelected_functional {Ω A D : Type*}
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (a : A)
    (xi : Ω) (f g : D)
    (hf : section16GreedyStepSelected candidate checks selected j a xi f)
    (hg : section16GreedyStepSelected candidate checks selected j a xi g) :
    f = g := by
  unfold section16GreedyStepSelected at hf hg
  rw [hf] at hg
  exact Option.some.inj hg

/-- Every one-slot selected message is an uncovered checked candidate. -/
theorem section16GreedyStepSelected_mem {Ω A D : Type*}
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (a : A)
    (xi : Ω) (f : D)
    (hf : section16GreedyStepSelected candidate checks selected j a xi f) :
    f ∈ section16GreedyUncovered candidate selected j xi ∧ checks a xi f := by
  classical
  unfold section16GreedyStepSelected section16GreedyStepChoice at hf
  by_cases hactive : section16GreedyActiveAt candidate checks selected j a xi
  · simp [hactive] at hf
    have hspec := Classical.choose_spec hactive
    subst f
    exact hspec
  · simp [hactive] at hf

/-- If a label is active, the one-slot selector actually selects the chosen
witness for that label. -/
theorem section16GreedyStepSelected_of_active {Ω A D : Type*}
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (a : A)
    (xi : Ω)
    (hactive : section16GreedyActiveAt candidate checks selected j a xi) :
    section16GreedyStepSelected candidate checks selected j a xi
      (Classical.choose hactive) := by
  classical
  unfold section16GreedyStepSelected section16GreedyStepChoice
  simp [hactive]

/-- Adding one greedy slot never increases a label's uncovered set. -/
theorem section16GreedyAfterStep_card_le {Ω A D : Type*}
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (a : A) (xi : Ω) :
    (section16GreedyAfterStepUncovered candidate checks selected j a xi).card
      ≤ (section16GreedyUncovered candidate selected j xi).card := by
  classical
  unfold section16GreedyAfterStepUncovered
  exact Finset.card_filter_le _ _

/-- At an active label, adding the greedy slot removes at least one uncovered
candidate. -/
theorem section16GreedyAfterStep_card_le_sub_one_of_active {Ω A D : Type*}
    [DecidableEq D]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (a : A) (xi : Ω)
    (hactive : section16GreedyActiveAt candidate checks selected j a xi) :
    ((section16GreedyAfterStepUncovered candidate checks selected j a xi).card : ℝ)
      ≤ ((section16GreedyUncovered candidate selected j xi).card : ℝ) - 1 := by
  classical
  let U := section16GreedyUncovered candidate selected j xi
  let f0 := Classical.choose hactive
  have hf0 : f0 ∈ U := (Classical.choose_spec hactive).1
  have hsel :
      section16GreedyStepSelected candidate checks selected j a xi f0 :=
    section16GreedyStepSelected_of_active candidate checks selected j a xi hactive
  have hsubset :
      section16GreedyAfterStepUncovered candidate checks selected j a xi ⊆ U.erase f0 := by
    intro f hf
    unfold section16GreedyAfterStepUncovered at hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_erase]
    refine ⟨?_, hf.1⟩
    intro hff0
    subst f
    exact hf.2 hsel
  have hcardNat :
      (section16GreedyAfterStepUncovered candidate checks selected j a xi).card
        ≤ (U.erase f0).card :=
    Finset.card_le_card hsubset
  have hcardReal :
      ((section16GreedyAfterStepUncovered candidate checks selected j a xi).card : ℝ)
        ≤ ((U.erase f0).card : ℝ) := by
    exact_mod_cast hcardNat
  have herase : (U.erase f0).card = U.card - 1 :=
    Finset.card_erase_of_mem hf0
  have hpos : 1 ≤ U.card :=
    Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨f0, hf0⟩)
  have heraseReal : ((U.erase f0).card : ℝ) = (U.card : ℝ) - 1 := by
    rw [herase, Nat.cast_sub hpos]
    norm_num
  rw [heraseReal] at hcardReal
  exact hcardReal

/-- One greedy step decreases the average uncovered count by at least the
probability mass of labels active for the chosen vertex. -/
theorem section16GreedyAfterStep_avg_card_le_sub_eventProb {Ω A D : Type*}
    [Fintype Ω] [DecidableEq D]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (a : A) :
    Probability.avg (fun xi : Ω =>
        ((section16GreedyAfterStepUncovered candidate checks selected j a xi).card : ℝ))
      ≤
    Probability.avg (fun xi : Ω =>
        ((section16GreedyUncovered candidate selected j xi).card : ℝ)) -
      Probability.eventProb (fun xi : Ω =>
        section16GreedyActiveAt candidate checks selected j a xi) := by
  classical
  have hpoint : ∀ xi : Ω,
      ((section16GreedyAfterStepUncovered candidate checks selected j a xi).card : ℝ)
        ≤
      ((section16GreedyUncovered candidate selected j xi).card : ℝ) -
        (if section16GreedyActiveAt candidate checks selected j a xi then (1 : ℝ) else 0) := by
    intro xi
    by_cases hactive : section16GreedyActiveAt candidate checks selected j a xi
    · have hdrop :=
        section16GreedyAfterStep_card_le_sub_one_of_active candidate checks selected j a xi
          hactive
      simpa [hactive] using hdrop
    · have hmono := section16GreedyAfterStep_card_le candidate checks selected j a xi
      have hmonoR :
          ((section16GreedyAfterStepUncovered candidate checks selected j a xi).card : ℝ)
            ≤ ((section16GreedyUncovered candidate selected j xi).card : ℝ) := by
        exact_mod_cast hmono
      simpa [hactive] using hmonoR
  unfold Probability.avg Probability.eventProb
  have hsum :
      (∑ xi : Ω,
          ((section16GreedyAfterStepUncovered candidate checks selected j a xi).card : ℝ))
        ≤
      ∑ xi : Ω,
          (((section16GreedyUncovered candidate selected j xi).card : ℝ) -
            (if section16GreedyActiveAt candidate checks selected j a xi then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum fun xi _ => hpoint xi
  calc
    (∑ xi : Ω,
        ((section16GreedyAfterStepUncovered candidate checks selected j a xi).card : ℝ)) /
        (Fintype.card Ω : ℝ)
        ≤
      (∑ xi : Ω,
          (((section16GreedyUncovered candidate selected j xi).card : ℝ) -
            (if section16GreedyActiveAt candidate checks selected j a xi then (1 : ℝ) else 0))) /
        (Fintype.card Ω : ℝ) := by
          exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ =
      (∑ xi : Ω, ((section16GreedyUncovered candidate selected j xi).card : ℝ)) /
          (Fintype.card Ω : ℝ) -
        (∑ xi : Ω,
            if section16GreedyActiveAt candidate checks selected j a xi then (1 : ℝ) else 0) /
          (Fintype.card Ω : ℝ) := by
          rw [Finset.sum_sub_distrib]
          ring

/-- The paper's one-step potential drain: if the chosen vertex is active on at
least a `δ` fraction of labels, then the average uncovered count drops by
`δ`. -/
theorem section16GreedyAfterStep_avg_card_le_sub_delta {Ω A D : Type*}
    [Fintype Ω] [DecidableEq D]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (a : A)
    {δ : ℝ}
    (hactiveMass :
      δ ≤ Probability.eventProb (fun xi : Ω =>
        section16GreedyActiveAt candidate checks selected j a xi)) :
    Probability.avg (fun xi : Ω =>
        ((section16GreedyAfterStepUncovered candidate checks selected j a xi).card : ℝ))
      ≤
    Probability.avg (fun xi : Ω =>
        ((section16GreedyUncovered candidate selected j xi).card : ℝ)) - δ := by
  have hdrop :=
    section16GreedyAfterStep_avg_card_le_sub_eventProb candidate checks selected j a
  linarith

/-- If a vertex is active at a label, that label contributes at least one
uncovered candidate. -/
theorem section16GreedyActive_eventProb_le_uncoveredAvg {Ω A D : Type*}
    [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (a : A) :
    Probability.eventProb (fun xi : Ω =>
        section16GreedyActiveAt candidate checks selected j a xi)
      ≤
    Probability.avg (fun xi : Ω =>
        ((section16GreedyUncovered candidate selected j xi).card : ℝ)) := by
  classical
  unfold Probability.eventProb Probability.avg
  have hpoint : ∀ xi : Ω,
      (if section16GreedyActiveAt candidate checks selected j a xi then (1 : ℝ) else 0)
        ≤ ((section16GreedyUncovered candidate selected j xi).card : ℝ) := by
    intro xi
    by_cases hactive : section16GreedyActiveAt candidate checks selected j a xi
    · have hactive' := hactive
      rcases hactive' with ⟨f, hfmem, _hchecks⟩
      have hpos : 0 < (section16GreedyUncovered candidate selected j xi).card :=
        Finset.card_pos.mpr ⟨f, hfmem⟩
      have hle : (1 : ℝ) ≤
          ((section16GreedyUncovered candidate selected j xi).card : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hpos
      rw [ite_eq_left hactive]
      exact hle
    · rw [ite_eq_right hactive]
      exact Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun xi _ => hpoint xi)
    (Nat.cast_nonneg _)

/-- A finite uniform average is bounded by a pointwise upper bound.  The
explicit nonnegativity hypothesis handles empty sample spaces with the
`avg = 0 / 0 = 0` convention. -/
theorem section16_avg_le_const {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ xi : Ω, f xi ≤ C) :
    Probability.avg f ≤ C := by
  classical
  unfold Probability.avg
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with hcard | hcard
  · have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp hcard
    simp [hC]
  · have hsum : (∑ xi : Ω, f xi) ≤ ∑ _xi : Ω, C :=
      Finset.sum_le_sum fun xi _ => hf xi
    have hcardR : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
      exact_mod_cast hcard
    calc
      (∑ xi : Ω, f xi) / (Fintype.card Ω : ℝ)
          ≤ (∑ _xi : Ω, C) / (Fintype.card Ω : ℝ) := by
            exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
      _ = C := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [ne_of_gt hcardR]

/-! #### Recursive finite greedy run for Proposition 16.4 -/

/-- A vertex is heavy in iteration `j` if it checks an uncovered candidate on at
least a `δ` fraction of labels.  This is Step 2 of the paper's greedy loop. -/
def section16GreedyHeavy {Ω A D : Type*} [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (δ : ℝ) (a : A) : Prop :=
  δ ≤ Probability.eventProb (fun xi : Ω =>
    section16GreedyActiveAt candidate checks selected j a xi)

/-- The vertex chosen in one recursive greedy slot, padding with `default` if no
heavy vertex exists. -/
noncomputable def section16GreedyChosenVertex {Ω A D : Type*} [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (δ : ℝ) (default : A) : A := by
  classical
  exact if h : ∃ a : A, section16GreedyHeavy candidate checks selected j δ a then
    Classical.choose h
  else
    default

/-- If a heavy vertex exists, the chosen vertex is heavy. -/
theorem section16GreedyChosenVertex_heavy {Ω A D : Type*} [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (selected : ℕ → Ω → D → Prop) (j : ℕ) (δ : ℝ) (default : A)
    (h : ∃ a : A, section16GreedyHeavy candidate checks selected j δ a) :
    section16GreedyHeavy candidate checks selected j δ
      (section16GreedyChosenVertex candidate checks selected j δ default) := by
  classical
  simp [section16GreedyChosenVertex, h, Classical.choose_spec h]

/-- The selected relation accumulated after `n` greedy slots.  Slot `n` is
added from the selected relation accumulated after the previous `n` slots, so
the definition follows exactly the paper's recursive uncovered-list loop. -/
noncomputable def section16GreedyRunSelectedUpTo {Ω A D : Type*} [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) : ℕ → ℕ → Ω → D → Prop
  | 0 => fun _ _ _ => False
  | n + 1 =>
      let prev := section16GreedyRunSelectedUpTo candidate checks δ default n
      let a := section16GreedyChosenVertex candidate checks prev n δ default
      fun k xi f =>
        prev k xi f ∨
          (k = n ∧ section16GreedyStepSelected candidate checks prev n a xi f)

/-- The composed vertex chosen for greedy slot `j`. -/
noncomputable def section16GreedyRunVertex {Ω A D : Type*} [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) (j : ℕ) : A :=
  section16GreedyChosenVertex candidate checks
    (section16GreedyRunSelectedUpTo candidate checks δ default j) j δ default

/-- Anything selected after `n` slots lives in one of the slots `< n`. -/
theorem section16GreedyRunSelectedUpTo_support {Ω A D : Type*} [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) :
    ∀ {n k : ℕ} {xi : Ω} {f : D},
      section16GreedyRunSelectedUpTo candidate checks δ default n k xi f →
        k < n := by
  intro n
  induction n with
  | zero =>
      intro k xi f h
      simp [section16GreedyRunSelectedUpTo] at h
  | succ n ih =>
      intro k xi f h
      dsimp [section16GreedyRunSelectedUpTo] at h
      rcases h with hprev | ⟨hk, _hstep⟩
      · exact Nat.lt_succ_of_lt (ih hprev)
      · rw [hk]
        exact Nat.lt_succ_self n

/-- The accumulated selected relation is functional on each slot and label. -/
theorem section16GreedyRunSelectedUpTo_functional {Ω A D : Type*} [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) :
    ∀ {n k : ℕ} {xi : Ω} {f g : D},
      section16GreedyRunSelectedUpTo candidate checks δ default n k xi f →
      section16GreedyRunSelectedUpTo candidate checks δ default n k xi g →
        f = g := by
  intro n
  induction n with
  | zero =>
      intro k xi f g hf _hg
      simp [section16GreedyRunSelectedUpTo] at hf
  | succ n ih =>
      intro k xi f g hf hg
      dsimp [section16GreedyRunSelectedUpTo] at hf hg
      rcases hf with hfprev | ⟨hkf, hfstep⟩
      · rcases hg with hgprev | ⟨hkg, _hgstep⟩
        · exact ih hfprev hgprev
        · subst k
          have hklt := section16GreedyRunSelectedUpTo_support candidate checks δ default hfprev
          exact (Nat.lt_irrefl n hklt).elim
      · rcases hg with hgprev | ⟨hkg, hgstep⟩
        · subst k
          have hklt := section16GreedyRunSelectedUpTo_support candidate checks δ default hgprev
          exact (Nat.lt_irrefl n hklt).elim
        · subst k
          exact section16GreedyStepSelected_functional candidate checks
            (section16GreedyRunSelectedUpTo candidate checks δ default n) n
            (section16GreedyRunVertex candidate checks δ default n) xi f g hfstep hgstep

/-- Any accumulated selected message is an uncovered checked candidate for the
vertex chosen in its own slot. -/
theorem section16GreedyRunSelectedUpTo_mem {Ω A D : Type*} [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) :
    ∀ {n k : ℕ} {xi : Ω} {f : D},
      section16GreedyRunSelectedUpTo candidate checks δ default n k xi f →
        f ∈ section16GreedyUncovered candidate
            (section16GreedyRunSelectedUpTo candidate checks δ default k) k xi ∧
          checks (section16GreedyRunVertex candidate checks δ default k) xi f := by
  intro n
  induction n with
  | zero =>
      intro k xi f h
      simp [section16GreedyRunSelectedUpTo] at h
  | succ n ih =>
      intro k xi f h
      dsimp [section16GreedyRunSelectedUpTo] at h
      rcases h with hprev | ⟨hk, hstep⟩
      · exact ih hprev
      · subst k
        simpa [section16GreedyRunVertex] using
          section16GreedyStepSelected_mem candidate checks
            (section16GreedyRunSelectedUpTo candidate checks δ default n) n
            (section16GreedyRunVertex candidate checks δ default n) xi f hstep

/-- The accumulated selected relation is monotone in the number of greedy
slots that have been run. -/
theorem section16GreedyRunSelectedUpTo_mono {Ω A D : Type*} [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) :
    ∀ {n m k : ℕ} {xi : Ω} {f : D},
      n ≤ m →
      section16GreedyRunSelectedUpTo candidate checks δ default n k xi f →
        section16GreedyRunSelectedUpTo candidate checks δ default m k xi f := by
  intro n m
  induction m with
  | zero =>
      intro k xi f hnm hsel
      have hn : n = 0 := Nat.eq_zero_of_le_zero hnm
      subst n
      exact hsel
  | succ m ih =>
      intro k xi f hnm hsel
      by_cases hnm' : n ≤ m
      · dsimp [section16GreedyRunSelectedUpTo]
        exact Or.inl (ih hnm' hsel)
      · have hn : n = m + 1 := by omega
        subst n
        exact hsel

/-- Running more greedy slots can only shrink the uncovered candidate set. -/
theorem section16GreedyRunUncovered_subset_of_le {Ω A D : Type*} [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) {n m : ℕ} (hnm : n ≤ m) (xi : Ω) :
    section16GreedyUncovered candidate
        (section16GreedyRunSelectedUpTo candidate checks δ default m) m xi
      ⊆
    section16GreedyUncovered candidate
        (section16GreedyRunSelectedUpTo candidate checks δ default n) n xi := by
  classical
  intro f hf
  unfold section16GreedyUncovered at hf ⊢
  rw [Finset.mem_filter] at hf ⊢
  refine ⟨hf.1, ?_⟩
  intro hcov
  rcases hcov with ⟨k, hk, hsel⟩
  exact hf.2 ⟨k, Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hk) hnm),
    section16GreedyRunSelectedUpTo_mono candidate checks δ default hnm hsel⟩

/-- If a vertex is active after more greedy slots, it was already active before
those extra slots were run. -/
theorem section16GreedyRunActive_mono_of_le {Ω A D : Type*} [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) {n m : ℕ} (hnm : n ≤ m) (a : A) (xi : Ω) :
    section16GreedyActiveAt candidate checks
        (section16GreedyRunSelectedUpTo candidate checks δ default m) m a xi →
      section16GreedyActiveAt candidate checks
        (section16GreedyRunSelectedUpTo candidate checks δ default n) n a xi := by
  intro hactive
  rcases hactive with ⟨f, hf, hchecks⟩
  exact ⟨f, section16GreedyRunUncovered_subset_of_le candidate checks δ default hnm xi hf,
    hchecks⟩

/-- After slot `n` is added, the uncovered set for iteration `n+1` is exactly
the one-step-after set from iteration `n`. -/
theorem section16GreedyRunUncovered_succ_eq_afterStep {Ω A D : Type*}
    [Fintype Ω] [DecidableEq D]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) (n : ℕ) (xi : Ω) :
    section16GreedyUncovered candidate
        (section16GreedyRunSelectedUpTo candidate checks δ default (n + 1)) (n + 1) xi
      =
    section16GreedyAfterStepUncovered candidate checks
      (section16GreedyRunSelectedUpTo candidate checks δ default n) n
      (section16GreedyRunVertex candidate checks δ default n) xi := by
  classical
  ext f
  constructor
  · intro hf
    unfold section16GreedyUncovered at hf
    rw [Finset.mem_filter] at hf
    unfold section16GreedyAfterStepUncovered section16GreedyUncovered
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨hf.1, ?_⟩, ?_⟩
    · intro hcov
      rcases hcov with ⟨k, hk, hsel⟩
      exact hf.2 ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)),
        Or.inl hsel⟩
    · intro hstep
      exact hf.2 ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), Or.inr ⟨rfl, hstep⟩⟩
  · intro hf
    unfold section16GreedyAfterStepUncovered section16GreedyUncovered at hf
    rw [Finset.mem_filter, Finset.mem_filter] at hf
    unfold section16GreedyUncovered
    rw [Finset.mem_filter]
    refine ⟨hf.1.1, ?_⟩
    intro hcov
    rcases hcov with ⟨k, hk, hsel⟩
    dsimp [section16GreedyRunSelectedUpTo] at hsel
    rcases hsel with hprev | ⟨hk_eq, hstep⟩
    · have hklt : k < n :=
        section16GreedyRunSelectedUpTo_support candidate checks δ default hprev
      exact hf.1.2 ⟨k, Finset.mem_range.mpr hklt, hprev⟩
    · subst k
      exact hf.2 hstep

/-- Average uncovered count at the start of iteration `n`. -/
noncomputable def section16GreedyRunPotential {Ω A D : Type*} [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) (n : ℕ) : ℝ :=
  Probability.avg (fun xi : Ω =>
    ((section16GreedyUncovered candidate
      (section16GreedyRunSelectedUpTo candidate checks δ default n) n xi).card : ℝ))

/-- Recursive potential drain: whenever slot `n` has a heavy vertex, moving to
slot `n+1` decreases the average uncovered count by at least `δ`. -/
theorem section16GreedyRunPotential_succ_le_sub_delta {Ω A D : Type*}
    [Fintype Ω] [DecidableEq D]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) (n : ℕ)
    (hheavy : ∃ a : A,
      section16GreedyHeavy candidate checks
        (section16GreedyRunSelectedUpTo candidate checks δ default n) n δ a) :
    section16GreedyRunPotential candidate checks δ default (n + 1)
      ≤ section16GreedyRunPotential candidate checks δ default n - δ := by
  classical
  have hchosen :=
    section16GreedyChosenVertex_heavy candidate checks
      (section16GreedyRunSelectedUpTo candidate checks δ default n) n δ default hheavy
  unfold section16GreedyRunPotential
  calc
    Probability.avg (fun xi : Ω =>
        ((section16GreedyUncovered candidate
          (section16GreedyRunSelectedUpTo candidate checks δ default (n + 1))
          (n + 1) xi).card : ℝ))
        =
      Probability.avg (fun xi : Ω =>
        ((section16GreedyAfterStepUncovered candidate checks
          (section16GreedyRunSelectedUpTo candidate checks δ default n) n
          (section16GreedyRunVertex candidate checks δ default n) xi).card : ℝ)) := by
          apply congrArg
          funext xi
          rw [section16GreedyRunUncovered_succ_eq_afterStep]
    _ ≤
      Probability.avg (fun xi : Ω =>
          ((section16GreedyUncovered candidate
            (section16GreedyRunSelectedUpTo candidate checks δ default n) n xi).card : ℝ)) -
        δ := by
          exact section16GreedyAfterStep_avg_card_le_sub_delta candidate checks
            (section16GreedyRunSelectedUpTo candidate checks δ default n) n
            (section16GreedyRunVertex candidate checks δ default n) hchosen

/-- If every earlier greedy slot was heavy, the recursive potential has dropped
by `n * δ` after `n` slots. -/
theorem section16GreedyRunPotential_le_initial_sub {Ω A D : Type*}
    [Fintype Ω] [DecidableEq D]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) :
    ∀ n : ℕ,
      (∀ j : ℕ, j < n →
        ∃ a : A,
          section16GreedyHeavy candidate checks
            (section16GreedyRunSelectedUpTo candidate checks δ default j) j δ a) →
      section16GreedyRunPotential candidate checks δ default n
        ≤ section16GreedyRunPotential candidate checks δ default 0 - (n : ℝ) * δ
  | 0, _hheavy => by
      rw [Nat.cast_zero, zero_mul, sub_zero]
  | n + 1, hheavy => by
      have hprev :
          section16GreedyRunPotential candidate checks δ default n
            ≤ section16GreedyRunPotential candidate checks δ default 0 - (n : ℝ) * δ := by
        exact section16GreedyRunPotential_le_initial_sub candidate checks δ default n
          (fun j hj => hheavy j (Nat.lt_succ_of_lt hj))
      have hstep :
          section16GreedyRunPotential candidate checks δ default (n + 1)
            ≤ section16GreedyRunPotential candidate checks δ default n - δ := by
        exact section16GreedyRunPotential_succ_le_sub_delta candidate checks δ default n
          (hheavy n (Nat.lt_succ_self n))
      calc
        section16GreedyRunPotential candidate checks δ default (n + 1)
            ≤ section16GreedyRunPotential candidate checks δ default n - δ := hstep
        _ ≤ (section16GreedyRunPotential candidate checks δ default 0 - (n : ℝ) * δ) -
              δ := by
              linarith
        _ = section16GreedyRunPotential candidate checks δ default 0 - ((n + 1 : ℕ) : ℝ) * δ := by
              rw [Nat.cast_add, Nat.cast_one]
              ring

/-- Generic halt theorem for the paper's potential argument: if the initial
average uncovered count is at most `δ * N` and every slot before `N` was heavy,
then no heavy vertex remains at slot `N`. -/
theorem section16GreedyRun_no_heavy_of_initial_budget {Ω A D : Type*}
    [Fintype Ω] [DecidableEq D]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    {δ : ℝ} (hδ0 : 0 < δ) (default : A) (N : ℕ)
    (hinit :
      section16GreedyRunPotential candidate checks δ default 0 ≤ δ * (N : ℝ))
    (hheavy :
      ∀ j : ℕ, j < N →
        ∃ a : A,
          section16GreedyHeavy candidate checks
            (section16GreedyRunSelectedUpTo candidate checks δ default j) j δ a) :
    ¬ ∃ a : A,
      section16GreedyHeavy candidate checks
        (section16GreedyRunSelectedUpTo candidate checks δ default N) N δ a := by
  intro hN
  rcases hN with ⟨a, ha⟩
  have hpotN :=
    section16GreedyRunPotential_le_initial_sub candidate checks δ default N hheavy
  have hpotN_nonpos :
      section16GreedyRunPotential candidate checks δ default N ≤ 0 := by
    nlinarith [hpotN, hinit]
  have hactive_le :
      Probability.eventProb (fun xi : Ω =>
          section16GreedyActiveAt candidate checks
            (section16GreedyRunSelectedUpTo candidate checks δ default N) N a xi)
        ≤ section16GreedyRunPotential candidate checks δ default N :=
    section16GreedyActive_eventProb_le_uncoveredAvg candidate checks
      (section16GreedyRunSelectedUpTo candidate checks δ default N) N a
  have hδle :
      δ ≤ section16GreedyRunPotential candidate checks δ default N :=
    le_trans ha hactive_le
  nlinarith

/-- Once an iteration has no heavy vertex, no later padded greedy iteration can
create one, because uncovered candidate sets only shrink. -/
theorem section16GreedyRun_no_heavy_of_no_heavy_at {Ω A D : Type*}
    [Fintype Ω]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    (δ : ℝ) (default : A) {n m : ℕ} (hnm : n ≤ m)
    (hno :
      ¬ ∃ a : A,
        section16GreedyHeavy candidate checks
          (section16GreedyRunSelectedUpTo candidate checks δ default n) n δ a) :
    ¬ ∃ a : A,
      section16GreedyHeavy candidate checks
        (section16GreedyRunSelectedUpTo candidate checks δ default m) m δ a := by
  intro hm
  rcases hm with ⟨a, ha⟩
  have hmono :
      Probability.eventProb (fun xi : Ω =>
          section16GreedyActiveAt candidate checks
            (section16GreedyRunSelectedUpTo candidate checks δ default m) m a xi)
        ≤
      Probability.eventProb (fun xi : Ω =>
          section16GreedyActiveAt candidate checks
            (section16GreedyRunSelectedUpTo candidate checks δ default n) n a xi) :=
    Probability.eventProb_mono
      (section16GreedyRunActive_mono_of_le candidate checks δ default hnm a)
  exact hno ⟨a, le_trans ha hmono⟩

/-- Unconditional halt theorem for the fixed-length padded greedy run.  Either
all earlier slots were heavy, so the potential budget forbids a heavy vertex at
slot `N`, or some earlier slot was already non-heavy and monotonicity keeps all
later slots non-heavy. -/
theorem section16GreedyRun_no_heavy_of_initial_budget_unconditional {Ω A D : Type*}
    [Fintype Ω] [DecidableEq D]
    (candidate : Ω → Finset D) (checks : A → Ω → D → Prop)
    {δ : ℝ} (hδ0 : 0 < δ) (default : A) (N : ℕ)
    (hinit :
      section16GreedyRunPotential candidate checks δ default 0 ≤ δ * (N : ℝ)) :
    ¬ ∃ a : A,
      section16GreedyHeavy candidate checks
        (section16GreedyRunSelectedUpTo candidate checks δ default N) N δ a := by
  classical
  by_cases hheavy :
      ∀ j : ℕ, j < N →
        ∃ a : A,
          section16GreedyHeavy candidate checks
            (section16GreedyRunSelectedUpTo candidate checks δ default j) j δ a
  · exact section16GreedyRun_no_heavy_of_initial_budget candidate checks hδ0 default N
      hinit hheavy
  · push Not at hheavy
    rcases hheavy with ⟨j, hj, hno⟩
    have hno' :
        ¬ ∃ a : A,
          section16GreedyHeavy candidate checks
            (section16GreedyRunSelectedUpTo candidate checks δ default j) j δ a := by
      intro hex
      rcases hex with ⟨a, ha⟩
      exact hno a ha
    exact section16GreedyRun_no_heavy_of_no_heavy_at candidate checks δ default
      (Nat.le_of_lt hj) hno'

/-! #### Proposition 16.4: concrete fixed-`a_out` greedy run -/

/-- The Prop-16.4 candidate list `L_{ξ_out}` for a fixed outer left vertex. -/
noncomputable def section16GreedyCandidateFor (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A) :
    input.outerTree.Omega → Finset input.numeric.inner.sourceDomain.Decoded :=
  fun xi_out => projection.candidateAt CA a_out xi_out

/-- The Prop-16.4 checked-candidate predicate for a fixed outer left vertex,
with the greedy vertex ranging only over the uniform inner-left carrier. -/
def section16GreedyChecksFor (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A) :
    geom.innerA → input.outerTree.Omega →
      input.numeric.inner.sourceDomain.Decoded → Prop :=
  fun a_in xi_out f =>
    section16ChecksCandidateAt input geom tupleD dflt CB hδ hδ1 projection CA
      (a_out, a_in) xi_out f

/-- The padding inner-left vertex used after the greedy loop has halted. -/
noncomputable def section16GreedyDefaultInnerA (input : Section16CompositionInput)
    (geom : Section16Geometry input) : geom.innerA :=
  Classical.choice (section16_innerA_nonempty input geom)

/-- The fixed-length selected relation produced by the Prop-16.4 greedy run for
one outer left vertex. -/
noncomputable def section16GreedySelectedFor (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A) :
    ℕ → input.outerTree.Omega → input.numeric.inner.sourceDomain.Decoded → Prop :=
  section16GreedyRunSelectedUpTo
    (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    (section16GreedyChecksFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    δ (section16GreedyDefaultInnerA input geom) (section16TargetOuterListLen input δ)

/-- The inner-left vertex chosen in greedy slot `j` for a fixed outer left
vertex. -/
noncomputable def section16GreedyVertexFor (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (j : ℕ) : geom.innerA :=
  section16GreedyRunVertex
    (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    (section16GreedyChecksFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    δ (section16GreedyDefaultInnerA input geom) j

/-- The concrete Prop-16.4 selected relation is functional at each slot and
outer label. -/
theorem section16GreedySelectedFor_functional (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (j : ℕ) (xi_out : input.outerTree.Omega)
    (f g : input.numeric.inner.sourceDomain.Decoded)
    (hf : section16GreedySelectedFor input geom tupleD dflt CB hδ hδ1 projection CA
      a_out j xi_out f)
    (hg : section16GreedySelectedFor input geom tupleD dflt CB hδ hδ1 projection CA
      a_out j xi_out g) :
    f = g := by
  classical
  unfold section16GreedySelectedFor at hf hg
  exact section16GreedyRunSelectedUpTo_functional
    (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    (section16GreedyChecksFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    δ (section16GreedyDefaultInnerA input geom) hf hg

/-- Every concrete selected message was checked by the composed vertex chosen
for that greedy slot. -/
theorem section16GreedySelectedFor_checked (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (j : ℕ) (xi_out : input.outerTree.Omega)
    (f : input.numeric.inner.sourceDomain.Decoded)
    (hf : section16GreedySelectedFor input geom tupleD dflt CB hδ hδ1 projection CA
      a_out j xi_out f) :
    f ∈ section16CheckedCandidatesAt input geom tupleD dflt CB hδ hδ1 projection CA
      (a_out, section16GreedyVertexFor input geom tupleD dflt CB hδ hδ1 projection CA a_out j)
      xi_out := by
  classical
  unfold section16GreedySelectedFor at hf
  have hmem := section16GreedyRunSelectedUpTo_mem
    (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    (section16GreedyChecksFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    δ (section16GreedyDefaultInnerA input geom) hf
  have hcandidate :
      f ∈ projection.candidateAt CA a_out xi_out := by
    unfold section16GreedyUncovered section16GreedyCandidateFor at hmem
    exact (Finset.mem_filter.mp hmem.1).1
  have hchecks :
      section16ChecksCandidateAt input geom tupleD dflt CB hδ hδ1 projection CA
        (a_out,
          section16GreedyVertexFor input geom tupleD dflt CB hδ hδ1 projection CA a_out j)
        xi_out f := by
    simpa [section16GreedyChecksFor, section16GreedyVertexFor] using hmem.2
  unfold section16CheckedCandidatesAt
  rw [Finset.mem_filter]
  exact ⟨hcandidate, hchecks⟩

/-- The initial average uncovered-list size is within the paper's potential
budget `δ · l_in*`. -/
theorem section16GreedyInitialPotentialFor_le (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A) :
    section16GreedyRunPotential
        (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
        (section16GreedyChecksFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
        δ (section16GreedyDefaultInnerA input geom) 0
      ≤ δ * (section16TargetOuterListLen input δ : ℝ) := by
  classical
  have hδ0 : 0 < δ := lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ
  have hC : 0 ≤ δ * (section16TargetOuterListLen input δ : ℝ) :=
    mul_nonneg (le_of_lt hδ0) (Nat.cast_nonneg _)
  unfold section16GreedyRunPotential
  refine section16_avg_le_const hC ?_
  intro xi_out
  have hsub :
      (((section16GreedyUncovered
          (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
          (section16GreedyRunSelectedUpTo
            (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
            (section16GreedyChecksFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
            δ (section16GreedyDefaultInnerA input geom) 0)
          0 xi_out).card : ℝ) ≤
        ((projection.candidateAt CA a_out xi_out).card : ℝ)) := by
    exact_mod_cast Finset.card_le_card (by
      intro f hf
      unfold section16GreedyUncovered section16GreedyCandidateFor at hf
      exact (Finset.mem_filter.mp hf).1)
  exact le_trans hsub
    (section16CandidateAt_card_le_delta_targetOuterListLen input geom tupleD dflt CB hδ hδ1
      projection CA a_out xi_out)

/-- The concrete Prop-16.4 run has no heavy inner-left vertex left after
`l_in*` slots. -/
theorem section16GreedyNoHeavyFor (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A) :
    ¬ ∃ a_in : geom.innerA,
      section16GreedyHeavy
        (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
        (section16GreedyChecksFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
        (section16GreedyRunSelectedUpTo
          (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
          (section16GreedyChecksFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
          δ (section16GreedyDefaultInnerA input geom) (section16TargetOuterListLen input δ))
        (section16TargetOuterListLen input δ) δ a_in := by
  classical
  have hδ0 : 0 < δ := lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ
  exact section16GreedyRun_no_heavy_of_initial_budget_unconditional
    (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    (section16GreedyChecksFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    hδ0 (section16GreedyDefaultInnerA input geom) (section16TargetOuterListLen input δ)
    (section16GreedyInitialPotentialFor_le input geom tupleD dflt CB hδ hδ1 projection CA a_out)

/-- The fiber of the composed edge distribution over a fixed outer left vertex
is exactly the Prop-16.4(b) sample space: an outgoing outer edge followed by an
inner edge in its `b_out` instance. -/
def section16_outOfLeftEquiv (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A) :
    {e : section16ComposedEdge input geom tupleD //
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1 = a_out} ≃
      section16ComposedEdgesOutOf input geom tupleD a_out where
  toFun := fun e => ⟨⟨e.1.1, e.2⟩, e.1.2⟩
  invFun := fun e => ⟨⟨e.1.1, e.2⟩, e.1.2⟩
  left_inv := by
    rintro ⟨⟨e_out, e_in⟩, hleft⟩
    rfl
  right_inv := by
    rintro ⟨⟨e_out, hleft⟩, e_in⟩
    rfl

/-- The fixed-`a_out` fiber, intersected with a bad event, is the corresponding
bad-event subtype of `section16ComposedEdgesOutOf`. -/
def section16_outOfLeftBadEquiv (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (Bad : section16ComposedEdge input geom tupleD → Prop)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A) :
    {e : section16ComposedEdge input geom tupleD //
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1 = a_out ∧
        Bad e} ≃
      {e : section16ComposedEdgesOutOf input geom tupleD a_out //
        Bad ⟨e.1.1, e.2⟩} where
  toFun := fun e => ⟨⟨⟨e.1.1, e.2.1⟩, e.1.2⟩, e.2.2⟩
  invFun := fun e => ⟨⟨e.1.1.1, e.1.2⟩, e.1.1.2, e.2⟩
  left_inv := by
    rintro ⟨⟨e_out, e_in⟩, hleft, hbad⟩
    rfl
  right_inv := by
    rintro ⟨⟨⟨e_out, hleft⟩, e_in⟩, hbad⟩
    rfl

/-- Averaging form of Proposition 16.4(b): a uniform bound on the fixed-`a_out`
sample spaces implies the global composed-edge bound used in the proof of
Proposition 16.2. -/
theorem section16_soundness_leftFiberReduction (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (Bad : section16ComposedEdge input geom tupleD → Prop) [DecidablePred Bad]
    {C : ℝ} (hC : 0 ≤ C)
    (hfiber : ∀ a_out,
      @Probability.eventProb (section16ComposedEdgesOutOf input geom tupleD a_out)
        (section16ComposedEdgesOutOfFintype input geom tupleD a_out)
        (fun e => Bad ⟨e.1.1, e.2⟩) ≤ C) :
    @Probability.eventProb (section16ComposedGraph input geom tupleD).Edge
        (section16ComposedGraph input geom tupleD).fintypeEdge Bad ≤ C := by
  classical
  let Gout := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph
  let := Gout.graph.fintypeA
  let := Gout.graph.decEqA
  let : ∀ e_out : Gout.graph.Edge,
      Fintype (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge :=
    fun e_out => (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
  change @Probability.eventProb (section16ComposedEdge input geom tupleD) inferInstance Bad ≤ C
  refine Probability.eventProb_le_of_fiber_card_bound
    (f := fun e : section16ComposedEdge input geom tupleD => Gout.graph.left e.1)
    (E := Bad) hC (fun a_out => ?_)
  let : Fintype (section16ComposedEdgesOutOf input geom tupleD a_out) :=
    section16ComposedEdgesOutOfFintype input geom tupleD a_out
  have hbad : Fintype.card
      {e : section16ComposedEdge input geom tupleD //
        Gout.graph.left e.1 = a_out ∧ Bad e}
      =
      Fintype.card {e : section16ComposedEdgesOutOf input geom tupleD a_out //
        Bad ⟨e.1.1, e.2⟩} :=
    Fintype.card_congr (section16_outOfLeftBadEquiv input geom tupleD Bad a_out)
  have hfib : Fintype.card
      {e : section16ComposedEdge input geom tupleD // Gout.graph.left e.1 = a_out}
      =
      Fintype.card (section16ComposedEdgesOutOf input geom tupleD a_out) :=
    Fintype.card_congr (section16_outOfLeftEquiv input geom tupleD a_out)
  rw [hbad, hfib]
  exact section16_cardSubtype_le_of_eventProb_le
    (fun e : section16ComposedEdgesOutOf input geom tupleD a_out => Bad ⟨e.1.1, e.2⟩)
    (hfiber a_out)

/-- The outer tree label read by a composed edge, viewed in the common
`Ω_out` carrier used by Proposition 16.4. -/
def section16ComposedOuterLabel (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (e : section16ComposedEdge input geom tupleD) : input.outerTree.Omega :=
  geom.readerOmega (geom.outerTuple tupleD)
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1)

/-- The uniform inner-left vertex read by the inner edge component of a composed
edge. -/
def section16ComposedInnerLeft (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (e : section16ComposedEdge input geom tupleD) : geom.innerA :=
  geom.innerAEquiv
    (section16QueriedPoints input geom tupleD
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
    ((section16InnerInstance input geom tupleD e.1).evalGraph.base.graph.left e.2)

/-- The final Prop-16.4 failure event: a satisfied composed edge reads an
inner-list message which is a Prop-16.3 projection candidate but remains
uncovered after the `l_in*` greedy slots for its outer left endpoint. -/
def section16GreedyFinalFailure (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (e : section16ComposedEdge input geom tupleD) : Prop :=
  (section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e ∧
    ∃ i0 ∈ List.range (section16InnerListLen input δ),
      section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0
        ∈ projection.candidateAt CA
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
          (section16ComposedOuterLabel input geom tupleD e) ∧
      (section16InnerInstance input geom tupleD e.1).evalGraph.EdgeReadsUnder
        (section16InducedInnerCA input geom tupleD e.1 CA)
        (section16InducedInnerCBAt input geom tupleD CB
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
        e.2
        (section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1)
          i0) ∧
      section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0
        ∈ section16GreedyUncovered
          (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1))
          (section16GreedySelectedFor input geom tupleD dflt CB hδ hδ1 projection CA
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1))
          (section16TargetOuterListLen input δ)
          (section16ComposedOuterLabel input geom tupleD e)

/-- The final failure event restricted to the fixed-`a_out` sample space of
Proposition 16.4(b). -/
def section16GreedyFinalFailureOutOf (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (e : section16ComposedEdgesOutOf input geom tupleD a_out) : Prop :=
  section16GreedyFinalFailure input geom tupleD dflt CB hδ hδ1 projection CA ⟨e.1.1, e.2⟩

/-- The final active event in the fixed-`a_out` sample space, after transporting
the sampled edge to its `(ξ_out,a_in)` marginal. -/
def section16GreedyFinalActiveOutOf (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (e : section16ComposedEdgesOutOf input geom tupleD a_out) : Prop :=
  section16GreedyActiveAt
    (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    (section16GreedyChecksFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    (section16GreedySelectedFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
    (section16TargetOuterListLen input δ)
    (section16OutOfInnerLeft input geom tupleD a_out e)
    (section16OutOfLabel input geom tupleD a_out e)

/-- A final failure sample in the fixed-`a_out` space is active for the
remaining uncovered-list predicate at the sampled `(ξ_out,a_in)`. -/
theorem section16GreedyFinalFailure_active_of_outOf (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (e : section16ComposedEdgesOutOf input geom tupleD a_out)
    (hfail : section16GreedyFinalFailureOutOf input geom tupleD dflt CB hδ hδ1
      projection CA a_out e) :
    section16GreedyFinalActiveOutOf input geom tupleD dflt CB hδ hδ1 projection CA
      a_out e := by
  classical
  unfold section16GreedyFinalFailureOutOf at hfail
  unfold section16GreedyFinalActiveOutOf
  rcases hfail with ⟨hsat, i0, _hi0, hcandidate, hread, huncovered⟩
  let f := section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1.1) i0
  have hchecked :
      section16ChecksCandidateAt input geom tupleD dflt CB hδ hδ1 projection CA
        ((section16ComposedGraph input geom tupleD).left ⟨e.1.1, e.2⟩)
        (section16ComposedOuterLabel input geom tupleD ⟨e.1.1, e.2⟩) f :=
    section16ChecksCandidateAt_of_edge input geom tupleD dflt CB hδ hδ1 projection CA
      ⟨e.1.1, e.2⟩ f hcandidate hsat hread
  refine ⟨f, ?_, ?_⟩
  · simpa [f, section16GreedyCandidateFor, section16GreedySelectedFor,
      section16ComposedOuterLabel, section16OutOfLabel, e.1.2] using huncovered
  · simpa [f, section16GreedyChecksFor, section16ComposedGraph,
      section16ComposedOuterLabel, section16ComposedInnerLeft,
      section16OutOfLabel, section16OutOfInnerLeft, e.1.2] using hchecked

/-- Proposition 16.4(b): the final uncovered/read failure has probability at
most `δ` in every fixed-`a_out` sample space. -/
theorem section16GreedyFinalFailure_outOf_bound (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A) :
    @Probability.eventProb (section16ComposedEdgesOutOf input geom tupleD a_out)
        (section16ComposedEdgesOutOfFintype input geom tupleD a_out)
      (section16GreedyFinalFailureOutOf input geom tupleD dflt CB hδ hδ1 projection CA a_out)
      ≤ δ := by
  classical
  let candidate :=
    section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out
  let checks :=
    section16GreedyChecksFor input geom tupleD dflt CB hδ hδ1 projection CA a_out
  let selected :=
    section16GreedySelectedFor input geom tupleD dflt CB hδ hδ1 projection CA a_out
  let N := section16TargetOuterListLen input δ
  have hδ0 : 0 < δ := lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ
  have hno := section16GreedyNoHeavyFor input geom tupleD dflt CB hδ hδ1 projection CA a_out
  have hlabelFibers :
      ∀ a_in : geom.innerA,
        @Probability.eventProb input.outerTree.Omega input.outerTree.omegaFintype
          (fun xi_out => section16GreedyActiveAt candidate checks selected N a_in xi_out)
          ≤ δ := by
    intro a_in
    have hnot :
        ¬ δ ≤
          @Probability.eventProb input.outerTree.Omega input.outerTree.omegaFintype
            (fun xi_out => section16GreedyActiveAt candidate checks selected N a_in xi_out) := by
      intro hheavy
      exact hno ⟨a_in, by
        unfold section16GreedyHeavy
        simpa [candidate, checks, selected, N, section16GreedySelectedFor] using hheavy⟩
    exact le_of_lt (lt_of_not_ge hnot)
  let activeEvent : section16ComposedEdgesOutOf input geom tupleD a_out → Prop :=
    section16GreedyFinalActiveOutOf input geom tupleD dflt CB hδ hδ1 projection CA a_out
  have hmono :
      @Probability.eventProb (section16ComposedEdgesOutOf input geom tupleD a_out)
          (section16ComposedEdgesOutOfFintype input geom tupleD a_out)
        (section16GreedyFinalFailureOutOf input geom tupleD dflt CB hδ hδ1 projection CA a_out)
        ≤
      @Probability.eventProb (section16ComposedEdgesOutOf input geom tupleD a_out)
          (section16ComposedEdgesOutOfFintype input geom tupleD a_out)
        activeEvent :=
    Probability.eventProb_mono (E :=
        section16GreedyFinalFailureOutOf input geom tupleD dflt CB hδ hδ1 projection CA a_out)
      (F := activeEvent)
      (fun e hfail =>
        section16GreedyFinalFailure_active_of_outOf input geom tupleD dflt CB hδ hδ1
          projection CA a_out e hfail)
  exact le_trans hmono
    (section16_outOfLabelInnerLeft_eventProb_le_of_labelFibers input geom tupleD a_out
      (fun x : input.outerTree.Omega × geom.innerA =>
        section16GreedyActiveAt candidate checks selected N x.2 x.1)
      (le_of_lt hδ0) hlabelFibers)

/-- Outside the final failure event, every satisfied/read projection candidate
has been selected by one of the greedy slots. -/
theorem section16GreedyFinalFailure_cover_good (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (e : section16ComposedEdge input geom tupleD) (i0 : ℕ)
    (hsat : (section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e)
    (hi0 : i0 ∈ List.range (section16InnerListLen input δ))
    (hcandidate :
      section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0
        ∈ projection.candidateAt CA
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
          (section16ComposedOuterLabel input geom tupleD e))
    (hread :
      (section16InnerInstance input geom tupleD e.1).evalGraph.EdgeReadsUnder
        (section16InducedInnerCA input geom tupleD e.1 CA)
        (section16InducedInnerCBAt input geom tupleD CB
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
        e.2
        (section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0))
    (hnotFailure :
      ¬ section16GreedyFinalFailure input geom tupleD dflt CB hδ hδ1 projection CA e) :
    ∃ j0 ∈ List.range (section16TargetOuterListLen input δ),
      section16GreedySelectedFor input geom tupleD dflt CB hδ hδ1 projection CA
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
        j0 (section16ComposedOuterLabel input geom tupleD e)
        (section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1)
          i0) := by
  classical
  let a_out := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1
  let xi_out := section16ComposedOuterLabel input geom tupleD e
  let f := section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0
  let N := section16TargetOuterListLen input δ
  by_contra hnone
  have hnotCovered :
      ¬ section16GreedyCovered
          (section16GreedySelectedFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
          N xi_out f := by
    intro hcovered
    rcases hcovered with ⟨j, hj, hsel⟩
    exact hnone ⟨j, List.mem_range.mpr (Finset.mem_range.mp hj), hsel⟩
  have huncovered :
      f ∈ section16GreedyUncovered
          (section16GreedyCandidateFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
          (section16GreedySelectedFor input geom tupleD dflt CB hδ hδ1 projection CA a_out)
          N xi_out := by
    unfold section16GreedyUncovered section16GreedyCandidateFor
    rw [Finset.mem_filter]
    exact ⟨by simpa [f, a_out, xi_out] using hcandidate, hnotCovered⟩
  exact hnotFailure ⟨hsat, i0, hi0, by simpa [f, a_out, xi_out] using hcandidate,
    by simpa [f] using hread, by simpa [f, a_out, xi_out, N] using huncovered⟩

/-- The finite greedy cover produced in the proof of Proposition 16.4, for one
fixed composed left assignment `CA`.

For each output slot `j0` and outer vertex `a_out`, the greedy algorithm either
selects a composed vertex `(a_out,a_in)` and one still-uncovered checked
candidate for each of enough labels, or pads with an arbitrary satisfying outer
assignment.  The selected relation is intentionally relational rather than a
function so that the paper's partial-assignment construction can be stated
without committing to an implementation of the iteration order. -/
structure Section16GreedyCover (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded) where
  /-- The composed left vertex chosen by the greedy iteration for this
  `(j0,a_out)` slot; in padding slots this is arbitrary. -/
  selectedVertex :
    ℕ → (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A → geom.innerA
  /-- The selected partial assignment for slot `j0` at `a_out`: at most one
  decoded message per outer label. -/
  selected :
    ℕ → (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A →
      input.outerTree.Omega → input.numeric.inner.sourceDomain.Decoded → Prop
  /-- The selected partial assignment is functional in the leaf label. -/
  selected_functional :
    ∀ j0 a_out xi_out f g,
      selected j0 a_out xi_out f → selected j0 a_out xi_out g → f = g
  /-- Every selected message was checked by the composed vertex chosen for that
  greedy slot. -/
  selected_checked :
    ∀ j0 a_out xi_out f,
      selected j0 a_out xi_out f →
        f ∈ section16CheckedCandidatesAt input geom tupleD dflt CB hδ hδ1 projection CA
          (a_out, selectedVertex j0 a_out) xi_out
  /-- The final uncovered/read failure event after the greedy algorithm halts. -/
  failure : section16ComposedEdge input geom tupleD → Prop
  /-- Proposition 16.4(b), in the fixed-`a_out` distribution used by the paper. -/
  failure_outOf_bound :
    ∀ a_out,
      @Probability.eventProb (section16ComposedEdgesOutOf input geom tupleD a_out)
          (section16ComposedEdgesOutOfFintype input geom tupleD a_out)
        (fun e => failure ⟨e.1.1, e.2⟩)
        ≤ δ
  /-- Outside the final failure event, every satisfied edge that reads a
  projection candidate is covered by one selected slot. -/
  cover_good :
    ∀ (e : section16ComposedEdge input geom tupleD) (i0 : ℕ),
      (section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e →
      i0 ∈ List.range (section16InnerListLen input δ) →
      section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0
        ∈ projection.candidateAt CA
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
          (geom.readerOmega (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1)) →
      (section16InnerInstance input geom tupleD e.1).evalGraph.EdgeReadsUnder
        (section16InducedInnerCA input geom tupleD e.1 CA)
        (section16InducedInnerCBAt input geom tupleD CB
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
        e.2
        (section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0) →
      ¬ failure e →
        ∃ j0 ∈ List.range (section16TargetOuterListLen input δ),
          selected j0
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
            (geom.readerOmega (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1))
            (section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1)
              i0)

/-- **Proposition 16.4 greedy uncovered-list kernel.**  Run the paper's
uncovered-list greedy algorithm for `l_in*` iterations at every outer vertex,
then package the selected checked messages and the final uncovered/read failure
event.  The probability bound is the potential-drain halt theorem transported
through the fixed-`a_out` joint `(ξ_out,a_in)` marginal. -/
noncomputable def section16_greedyCover (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded) :
    Section16GreedyCover input geom tupleD dflt CB hδ hδ1 projection CA := by
  classical
  refine
    { selectedVertex := fun j0 a_out =>
        section16GreedyVertexFor input geom tupleD dflt CB hδ hδ1 projection CA a_out j0
      selected := fun j0 a_out =>
        section16GreedySelectedFor input geom tupleD dflt CB hδ hδ1 projection CA a_out j0
      selected_functional := ?_
      selected_checked := ?_
      failure := section16GreedyFinalFailure input geom tupleD dflt CB hδ hδ1 projection CA
      failure_outOf_bound := ?_
      cover_good := ?_ }
  · intro j0 a_out xi_out f g hf hg
    exact section16GreedySelectedFor_functional input geom tupleD dflt CB hδ hδ1
      projection CA a_out j0 xi_out f g hf hg
  · intro j0 a_out xi_out f hsel
    exact section16GreedySelectedFor_checked input geom tupleD dflt CB hδ hδ1 projection CA
      a_out j0 xi_out f hsel
  · intro a_out
    change @Probability.eventProb (section16ComposedEdgesOutOf input geom tupleD a_out)
        (section16ComposedEdgesOutOfFintype input geom tupleD a_out)
        (section16GreedyFinalFailureOutOf input geom tupleD dflt CB hδ hδ1 projection CA a_out) ≤ δ
    exact
      section16GreedyFinalFailure_outOf_bound input geom tupleD dflt CB hδ hδ1
        projection CA a_out
  · intro e i0 hsat hi0 hcandidate hread hnotFailure
    simpa [section16ComposedOuterLabel] using
      section16GreedyFinalFailure_cover_good input geom tupleD dflt CB hδ hδ1 projection CA
        e i0 hsat hi0 hcandidate hread hnotFailure

/-- The outer assignment produced from one greedy slot by completing its
selected checked candidates through Def 7.5. -/
noncomputable def section16GreedyCAoutAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (cover : Section16GreedyCover input geom tupleD dflt CB hδ hδ1 projection CA)
    (j0 : ℕ)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A) :
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).SigmaA.Decoded :=
  Classical.choose
    (section16CheckedSelection_outerCompletion input geom tupleD dflt CB hδ hδ1 projection CA
      (a_out, cover.selectedVertex j0 a_out)
      (cover.selected j0 a_out)
      (cover.selected_functional j0 a_out)
      (cover.selected_checked j0 a_out))

/-- The outer assignment completed from greedy slot `j0` satisfies the outer vertex constraint
at `a_out`. -/
theorem section16GreedyCAoutAt_sat (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (cover : Section16GreedyCover input geom tupleD dflt CB hδ hδ1 projection CA)
    (j0 : ℕ)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A) :
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.sat a_out
      (section16GreedyCAoutAt input geom tupleD dflt CB hδ hδ1 projection CA cover j0 a_out) :=
  (Classical.choose_spec
    (section16CheckedSelection_outerCompletion input geom tupleD dflt CB hδ hδ1 projection CA
      (a_out, cover.selectedVertex j0 a_out)
      (cover.selected j0 a_out)
      (cover.selected_functional j0 a_out)
      (cover.selected_checked j0 a_out))).1

/-- On every label selected in greedy slot `j0`, the projection of the completed outer
assignment is the selected message, transported to the outer target domain. -/
theorem section16GreedyCAoutAt_proj (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (cover : Section16GreedyCover input geom tupleD dflt CB hδ hδ1 projection CA)
    (j0 : ℕ)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (ξ : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Omega)
    (f : input.numeric.inner.sourceDomain.Decoded)
    (hsel : cover.selected j0 a_out (geom.readerOmega (geom.outerTuple tupleD) ξ) f) :
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.proj a_out
        (section16GreedyCAoutAt input geom tupleD dflt CB hδ hδ1 projection CA cover j0 a_out)
        ξ =
      geom.innerMsgToOuterTarget f :=
  (Classical.choose_spec
    (section16CheckedSelection_outerCompletion input geom tupleD dflt CB hδ hδ1 projection CA
      (a_out, cover.selectedVertex j0 a_out)
      (cover.selected j0 a_out)
      (cover.selected_functional j0 a_out)
      (cover.selected_checked j0 a_out))).2 ξ f hsel

/-- **Proposition 16.4, greedy satisfaction-step output.**  Given the projection
candidate lists from Prop 16.3, it constructs the target outer assignments
`C_{A_out,j}`.  Outside its failure event, whenever an inner edge reads a message
from both the padded inner list and the projection candidate list, one of the
target outer assignments makes `e_out` satisfied with the matching
`C_{B_out,i₀}`.

This is the paper's greedy uncovered-assignment covering algorithm.  The fixed-`a_out` bound is the
paper's Prop 16.4(b) statement; the global bound is its averaged consequence used by Prop 16.2. -/
structure Section16Prop164SatisfactionStep (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1) where
  /-- The target outer assignments `C_{A_out,j}`.  They depend on the fixed
  composed assignment `CA`, as in the paper's "Fix `C_A`" proof. -/
  CAoutOf :
    ((section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded) →
      ℕ → (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A →
        (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).SigmaA.Decoded
  /-- The satisfaction-step bad event. -/
  satisfactionFailure :
    ((section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded) →
      (section16ComposedGraph input geom tupleD).Edge → Prop
  /-- Prop 16.4(b) probability bound for a fixed outer left vertex `a_out`,
  with randomness over an outgoing outer edge and then the corresponding inner
  edge. -/
  satisfactionFailure_outOf_bound :
    ∀ (CA : (section16ComposedGraph input geom tupleD).A →
        (section16ComposedSigmaA input geom).Decoded)
      (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A),
      @Probability.eventProb (section16ComposedEdgesOutOf input geom tupleD a_out)
          (section16ComposedEdgesOutOfFintype input geom tupleD a_out)
        (fun e => satisfactionFailure CA ⟨e.1.1, e.2⟩)
        ≤ δ
  /-- Outside the satisfaction failure, a checked uncovered projection candidate
  is covered by one target outer assignment. -/
  satisfaction_good :
    ∀ (CA : (section16ComposedGraph input geom tupleD).A →
        (section16ComposedSigmaA input geom).Decoded)
      (e : section16ComposedEdge input geom tupleD) (i0 : ℕ),
      (section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e →
      ¬ satisfactionFailure CA e →
      i0 ∈ List.range (section16InnerListLen input δ) →
      section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0
        ∈ projection.candidateAt CA
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
          (geom.readerOmega (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1)) →
      (section16InnerInstance input geom tupleD e.1).evalGraph.EdgeReadsUnder
        (section16InducedInnerCA input geom tupleD e.1 CA)
        (section16InducedInnerCBAt input geom tupleD CB
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
        e.2
        (section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0) →
        ∃ j0 ∈ List.range (section16TargetOuterListLen input δ),
          (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            (CAoutOf CA j0) (section16CBoutAt input geom tupleD dflt CB hδ hδ1 i0) e.1
  /-- Proposition 16.4(a): every constructed target outer assignment satisfies
  the outer vertex constraints. -/
  CAout_sat :
    ∀ (CA : (section16ComposedGraph input geom tupleD).A →
        (section16ComposedSigmaA input geom).Decoded)
      (j0 : ℕ)
      (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A),
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.sat
        a_out (CAoutOf CA j0 a_out)

/-- Prop 16.3's fixed-outer-edge probability bound: after fixing `e_out`, the
explicit projection-failure event is small over the inner edge
`e_in ∈ E_in^{b_out}`.  This is the statement as given in the paper, proved by applying
Lemma 6.8 on the corresponding inner fiber and transporting its agreement list
across the uniform inner `A` equivalence. -/
theorem section16ProjectionFailureEvent_fiber_bound (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge) :
    @Probability.eventProb (section16InnerEdge input geom tupleD e_out)
        (section16InnerGraph input geom tupleD e_out).fintypeEdge
      (fun e_in =>
        section16ProjectionFailureEvent input geom tupleD CB hδ hδ1 CA ⟨e_out, e_in⟩)
      ≤ (geom.innerSoundnessConstant + 1) * δ := by
  classical
  have hδ0 : 0 < δ := lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ
  let tupleIn := section16QueriedPoints input geom tupleD
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)
  let C := section16InnerInstance input geom tupleD e_out
  let Bad : C.evalGraph.base.graph.Edge → Prop := fun e_in =>
    section16ProjectionFailureEvent input geom tupleD CB hδ hδ1 CA ⟨e_out, e_in⟩
  let CBIn := section16InducedInnerCBAt input geom tupleD CB
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)
  let CAIn := section16InducedInnerCA input geom tupleD e_out CA
  change @Probability.eventProb C.evalGraph.base.graph.Edge C.evalGraph.base.graph.fintypeEdge Bad
    ≤ (geom.innerSoundnessConstant + 1) * δ
  have hδ_min : C.quality.deltaMin ≤ δ := by
    change (input.numeric.inner.instanceOf tupleIn).quality.deltaMin ≤ δ
    rw [input.numeric.inner.output_quality_eq tupleIn]
    exact section16_innerDeltaMin_le input hδ
  have hlMax_pos : 0 < C.quality.listMax.bound δ := by
    change 0 < (input.numeric.inner.instanceOf tupleIn).quality.listMax.bound δ
    rw [input.numeric.inner.output_quality_eq tupleIn]
    exact input.numeric.inner.quality.listMax.positive δ hδ0 hδ1
  let LemmaBad : C.evalGraph.base.graph.Edge → Prop := fun e_in =>
    C.evalGraph.base.graph.SatisfiesEdgeUnder CAIn CBIn e_in ∧
      C.evalGraph.PointEvalMatches CAIn
        (fun a_in : C.evalGraph.base.graph.A =>
          section16ProjectionPointEvalAt input geom tupleD CA
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
            (geom.readerOmega (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out))
            (geom.innerAEquiv tupleIn a_in))
        (C.evalGraph.base.graph.left e_in) ∧
      ∀ f,
        f ∈ (C.listDecoding CBIn hδ_min hδ1).choose →
        f ∈ pointAgreementList
          (fun a_in : C.evalGraph.base.graph.A =>
            geom.innerPointAssoc (geom.innerAEquiv tupleIn a_in))
          (fun a_in : C.evalGraph.base.graph.A =>
            section16ProjectionPointEvalAt input geom tupleD CA
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
              (geom.readerOmega (geom.outerTuple tupleD)
                ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out))
              (geom.innerAEquiv tupleIn a_in))
          (δ / C.quality.listMax.bound δ) →
        ¬ C.evalGraph.EdgeReadsUnder CAIn CBIn e_in f
  have hlemma :
      @Probability.eventProb C.evalGraph.base.graph.Edge
          C.evalGraph.base.graph.fintypeEdge LemmaBad
        ≤ (C.soundnessConstant + 1) * δ := by
    exact lemma68_pointListDecoding_explicit
      C
      (fun a_in : C.evalGraph.base.graph.A => geom.innerPointAssoc (geom.innerAEquiv tupleIn a_in))
      (by
        intro a_in
        change (input.numeric.inner.instanceOf tupleIn).evalGraph.point a_in =
          geom.innerPointAssoc (geom.innerAEquiv tupleIn a_in)
        exact geom.innerPointAssoc_uniform tupleIn a_in)
      (fun a_in : C.evalGraph.base.graph.A =>
        section16ProjectionPointEvalAt input geom tupleD CA
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
          (geom.readerOmega (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out))
          (geom.innerAEquiv tupleIn a_in))
      hδ_min hδ1 hlMax_pos CBIn CAIn
  have hmono :
      @Probability.eventProb C.evalGraph.base.graph.Edge
          C.evalGraph.base.graph.fintypeEdge
        Bad
        ≤ @Probability.eventProb C.evalGraph.base.graph.Edge
            C.evalGraph.base.graph.fintypeEdge LemmaBad := by
    refine Probability.eventProb_mono ?_
    intro e_in hbad
    dsimp [LemmaBad, Bad, section16ProjectionFailureEvent, C, CAIn, CBIn, tupleIn] at hbad ⊢
    refine ⟨hbad.1, hbad.2.1, ?_⟩
    intro f hfmsg hfcand hread
    have hfmsg' :
        f ∈ section16InnerMsgs input geom tupleD CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out) := by
      exact hfmsg
    have hfcandInner :
        f ∈ pointAgreementList
          (fun a_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.A =>
            geom.innerPointAssoc (geom.innerAEquiv tupleIn a_in))
          (fun a_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.A =>
            section16ProjectionPointEvalAt input geom tupleD CA
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
              (geom.readerOmega (geom.outerTuple tupleD)
                ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out))
              (geom.innerAEquiv tupleIn a_in))
          (δ / input.numeric.inner.quality.listMax.bound δ) := by
      simpa [C, section16InnerInstance, section16InnerInstanceAt, tupleIn,
        input.numeric.inner.output_quality_eq tupleIn] using hfcand
    rw [section16ProjectionCandidateList_fiber_eq input geom tupleD CA e_out δ] at hfcandInner
    exact hbad.2.2 f hfmsg' hfcandInner hread
  refine le_trans hmono ?_
  refine le_trans hlemma ?_
  have hconst :
      C.soundnessConstant + 1 ≤ geom.innerSoundnessConstant + 1 := by
    have hsc := geom.inner_soundnessConstant_le tupleIn
    change (input.numeric.inner.instanceOf tupleIn).soundnessConstant
        ≤ geom.innerSoundnessConstant at hsc
    change (input.numeric.inner.instanceOf tupleIn).soundnessConstant + 1
        ≤ geom.innerSoundnessConstant + 1
    nlinarith
  exact mul_le_mul_of_nonneg_right hconst (le_of_lt hδ0)

/-- Global averaged consequence of Prop 16.3: the explicit projection-failure
event is small over the composed dependent edge distribution. -/
theorem section16ProjectionFailureEvent_bound (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded) :
    @Probability.eventProb (section16ComposedGraph input geom tupleD).Edge
        (section16ComposedGraph input geom tupleD).fintypeEdge
      (section16ProjectionFailureEvent input geom tupleD CB hδ hδ1 CA)
      ≤ (geom.innerSoundnessConstant + 1) * δ := by
  classical
  let Bad : section16ComposedEdge input geom tupleD → Prop :=
    section16ProjectionFailureEvent input geom tupleD CB hδ hδ1 CA
  have hδ0 : 0 < δ := lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ
  have hC : 0 ≤ (geom.innerSoundnessConstant + 1) * δ := by
    nlinarith [geom.innerSoundnessConstant_nonneg, le_of_lt hδ0]
  change @Probability.eventProb (section16ComposedGraph input geom tupleD).Edge
      (section16ComposedGraph input geom tupleD).fintypeEdge Bad
    ≤ (geom.innerSoundnessConstant + 1) * δ
  exact section16_soundness_fiberReduction input geom tupleD Bad hC
    (fun e_out =>
      section16ProjectionFailureEvent_fiber_bound input geom tupleD CB hδ hδ1 CA e_out)

/--
**The read identity bridge.**  The inner read of the selected
`C_{B_out,i₀}(b_out)` value and an outer read of `fout` under
`C_{B_out,i₀}` imply that the composed right-reader edge reads `fout`.

The proof uses the `Section16Geometry.innerMsgToOuterTarget_eval` law, the
inner edge-read tuple component, and the outer right-reader read of `fout`. -/
theorem section16_readBridge (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) :
    Section16ReadBridge input geom tupleD dflt CB hδ hδ1 := by
  classical
  intro CA e i0 fout CAout hInner hOuter
  rcases e with ⟨e_out, e_in⟩
  let b_out :=
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
  let tupleIn := section16QueriedPoints input geom tupleD b_out
  let b_in :=
    (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.right e_in
  let fin := section16InnerMsgAt input geom tupleD dflt CB hδ hδ1 b_out i0
  have hOuterReads :
      ∀ q : Fin input.numeric.outer.tupleArity,
        (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.eval b_out
            (geom.innerMsgToOuterTarget fin) q =
          fout.1 (tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.tupleIndex b_out)
            q) := by
    unfold RightComposableEvaluationGraph.EdgeReadsUnder
      RightComposableEvaluationGraph.EdgeReads
      RightComposableEvaluationGraph.VertexReads at hOuter
    intro q
    have h := hOuter q
    simpa [section16CBoutAt, b_out, fin, Section16Geometry.outerTuple] using h
  have hInnerReads :
      ∀ q : Fin input.numeric.outer.tupleArity,
        (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.eval b_in
            (section16InducedInnerCBAt input geom tupleD CB b_out b_in)
            (section16VertexSlot input q) =
          fin.1 (geom.innerSourceEquiv.symm
            (geom.targetEvalPoints (geom.outerTuple tupleD) b_out q)) := by
    unfold RightTuplePointEvaluationGraph.EdgeReadsUnder
      RightTuplePointEvaluationGraph.EdgeReads at hInner
    intro q
    have h := hInner.1 (section16VertexSlot input q)
    simpa [section16InnerInstance, section16InnerInstanceAt, section16InducedInnerCBAt,
      b_out, b_in, tupleIn, fin, section16QueriedPoints, section16VertexSlot] using h
  unfold RightComposableEvaluationGraph.EdgeReadsUnder
    RightComposableEvaluationGraph.EdgeReads
    RightComposableEvaluationGraph.VertexReads
  intro q
  simp [section16ComposedEvalGraph, section16ComposedGraph, section16ComposedTupleIndex,
    section16ComposedEval, section16InnerInstance, section16InnerInstanceAt]
  calc
    geom.composedValueEquiv
        ((section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.eval b_in
          (section16InducedInnerCBAt input geom tupleD CB b_out b_in)
          (section16VertexSlot input q))
        =
      geom.composedValueEquiv
        (fin.1 (geom.innerSourceEquiv.symm
          (geom.targetEvalPoints (geom.outerTuple tupleD) b_out q))) := by
          rw [hInnerReads q]
    _ =
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.eval b_out
        (geom.innerMsgToOuterTarget fin) q := by
          rw [← geom.innerMsgToOuterTarget_eval (geom.outerTuple tupleD) b_out fin q]
    _ = fout.1 (tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.tupleIndex b_out)
        q) := hOuterReads q

/--
**Proposition 16.3, projection step.**  For each fixed composed left assignment
`CA`, construct the candidate lists `f_{a_out,ξ_out,*}` by applying Lemma 6.8 to
the inner RM-RPR with the point-evaluation function
`section16ProjectionPointEval`; outside an `O(δ)` event, every satisfied
composed edge reads a message in the intersection of the inner list for `b_out`
and the projection candidate list for `(a_out,ξ_out)`.

The Lemma-6.8 specialization, repetition-distance side condition, and
per-fiber-to-composed averaging are discharged by
`section16ProjectionFailureEvent_bound`. -/
noncomputable def section16_prop163ProjectionFamily (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) :
    Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1 := by
  classical
  refine
    { candidateAt := fun CA a_out xi_out =>
        section16ProjectionCandidateList input geom tupleD CA a_out xi_out δ
      candidateAt_card_le := ?_
      projectionFailure := section16ProjectionFailureEvent input geom tupleD CB hδ hδ1
      projectionFailure_fiber_bound := ?_
      projectionFailure_bound := ?_
      projection_good := ?_ }
  · intro CA a_out xi_out
    exact section16ProjectionCandidateList_card_le input geom tupleD CA a_out xi_out hδ hδ1
  · intro CA e_out
    exact section16ProjectionFailureEvent_fiber_bound input geom tupleD CB hδ hδ1 CA e_out
  · intro CA
    exact section16ProjectionFailureEvent_bound input geom tupleD CB hδ hδ1 CA
  · intro CA e hsat hnotfail
    by_contra hnone
    apply hnotfail
    refine ⟨?_, ?_, ?_⟩
    · exact section16_composedSatisfiesEdge_innerSatisfies input geom tupleD CA CB e hsat
    · exact section16_projectionPointEvalAt_matches_edge input geom tupleD CA CB e hsat
    · intro f hfmsg hfcand hread
      obtain ⟨i0, hi0, hmsg⟩ :=
        section16InnerMsgs_mem_bridge input geom tupleD dflt CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1)
          f hfmsg
      apply hnone
      refine ⟨i0, hi0, ?_, ?_⟩
      · rw [hmsg]
        exact hfcand
      · rw [hmsg]
        exact hread

/--
**Proposition 16.4, greedy satisfaction step.**  Given the Prop-16.3 candidate
lists, run the uncovered-assignment greedy algorithm at each outer left vertex
to construct `l_in*` satisfying outer assignments.  The numeric drain
`l'_in ≤ δ·l_in*`, checked-candidate consistency, fixed-`a_out` sample space,
joint marginal, final failure probability bound, and Def-7.5 completion step
are all supplied by `section16_greedyCover` and its supporting lemmas above. -/
noncomputable def section16_prop164SatisfactionStep (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1) :
    Section16Prop164SatisfactionStep input geom tupleD dflt CB hδ hδ1 projection := by
  classical
  refine
    { CAoutOf := fun CA j0 a_out =>
        let cover := section16_greedyCover input geom tupleD dflt CB hδ hδ1 projection CA
        section16GreedyCAoutAt input geom tupleD dflt CB hδ hδ1 projection CA cover j0 a_out
      satisfactionFailure := fun CA e =>
        (section16_greedyCover input geom tupleD dflt CB hδ hδ1 projection CA).failure e
      satisfactionFailure_outOf_bound := ?_
      satisfaction_good := ?_
      CAout_sat := ?_ }
  · intro CA a_out
    exact (section16_greedyCover input geom tupleD dflt CB hδ hδ1 projection CA).failure_outOf_bound
      a_out
  · intro CA e i0 hsat hnotfail hi0 hcandidate hread
    let cover := section16_greedyCover input geom tupleD dflt CB hδ hδ1 projection CA
    obtain ⟨j0, hj0, hsel⟩ := cover.cover_good e i0 hsat hi0 hcandidate hread hnotfail
    refine ⟨j0, hj0, ?_⟩
    unfold ComposableConstraintGraph.SatisfiesEdgeUnder ComposableConstraintGraph.SatisfiesEdge
    dsimp [section16CBoutAt]
    constructor
    · exact section16GreedyCAoutAt_sat input geom tupleD dflt CB hδ hδ1 projection CA cover j0
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
    · exact section16GreedyCAoutAt_proj input geom tupleD dflt CB hδ hδ1 projection CA cover j0
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e.1)
        (section16InnerMsgAt input geom tupleD dflt CB hδ hδ1
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1) i0)
        hsel
  · intro CA j0 a_out
    let cover := section16_greedyCover input geom tupleD dflt CB hδ hδ1 projection CA
    exact section16GreedyCAoutAt_sat input geom tupleD dflt CB hδ hδ1 projection CA cover j0 a_out

/-- The Prop-16.2 cover used by the §16 soundness core.  It is not
the final list-decoding law: it records a target
outer-assignment cover plus its `O(δ)` failure bound.  The `bad_subset` field is
the result of Proposition 16.2 together with the paper's read-identity bridge
from an outer read of an `i₀` block to a composed read of the corresponding
message. -/
structure Section16Prop162Cover (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδout : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).quality.deltaMin
      ≤ section16OuterThreshold input δ)
    (hδout1 : section16OuterThreshold input δ < 1) where
  /-- The target outer assignments `C_{A_out,j}` from Proposition 16.2, for each
  fixed composed left assignment `CA`. -/
  CAoutOf :
    ((section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded) →
      ℕ → (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A →
        (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).SigmaA.Decoded
  /-- The residual target-assignment failure event of Proposition 16.2. -/
  targetFailure :
    ((section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Decoded) →
      (section16ComposedGraph input geom tupleD).Edge → Prop
  /-- Proposition 16.2's probability bound for the residual failure event. -/
  targetFailure_bound :
    ∀ CA : (section16ComposedGraph input geom tupleD).A →
        (section16ComposedSigmaA input geom).Decoded,
      @Probability.eventProb (section16ComposedGraph input geom tupleD).Edge
          (section16ComposedGraph input geom tupleD).fintypeEdge
        (targetFailure CA)
        ≤ (2 * geom.innerSoundnessConstant + 2) * δ
  /-- Every composed bad edge is either in the Prop-16.2 residual failure event,
  or in one of the outer-closure events for a pair `(i₀,j₀)`. -/
  bad_subset :
    ∀ (CA : (section16ComposedGraph input geom tupleD).A →
        (section16ComposedSigmaA input geom).Decoded)
      (e : (section16ComposedGraph input geom tupleD).Edge),
      ((section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e ∧
        ∀ f, f ∈ section16ComposedMessages input geom tupleD dflt CB hδ hδ1 hδout hδout1 →
          ¬ (section16ComposedEvalGraph input geom tupleD).EdgeReadsUnder CA CB e f) →
        targetFailure CA e ∨
          ∃ i0 ∈ List.range (section16InnerListLen input δ),
            ∃ j0 ∈ List.range (section16TargetOuterListLen input δ),
              section16OuterClosureEvent input geom tupleD dflt CB hδ hδ1 hδout hδout1
                i0 (CAoutOf CA j0) e

/-- **Proposition 16.2 from Propositions 16.3 and 16.4 plus the read bridge.**
The proof is the paper paragraph after Proposition 16.4: split the bad edge into
projection failure, satisfaction failure, or an `(i₀,j₀)` outer-closure event;
then use the read bridge to turn an outer read into a composed read, contradicting
the composed bad event. -/
def section16_prop162Cover_of_prop163_prop164 (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδout : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).quality.deltaMin
      ≤ section16OuterThreshold input δ)
    (hδout1 : section16OuterThreshold input δ < 1)
    (projection : Section16Prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1)
    (satisfaction :
      Section16Prop164SatisfactionStep input geom tupleD dflt CB hδ hδ1 projection)
    (readBridge : Section16ReadBridge input geom tupleD dflt CB hδ hδ1) :
    Section16Prop162Cover input geom tupleD dflt CB hδ hδ1 hδout hδout1 := by
  classical
  refine
    { CAoutOf := satisfaction.CAoutOf
      targetFailure := fun CA e =>
        projection.projectionFailure CA e ∨ satisfaction.satisfactionFailure CA e
      targetFailure_bound := ?_
      bad_subset := ?_ }
  · intro CA
    refine le_trans (Probability.eventProb_or_le _ _) ?_
    have hproj := projection.projectionFailure_bound CA
    have hsat : @Probability.eventProb (section16ComposedGraph input geom tupleD).Edge
        (section16ComposedGraph input geom tupleD).fintypeEdge
        (satisfaction.satisfactionFailure CA)
        ≤ δ :=
      @section16_soundness_leftFiberReduction input geom tupleD
        (satisfaction.satisfactionFailure CA) (fun _ => Classical.propDecidable _) δ
        (le_of_lt (lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ))
        (satisfaction.satisfactionFailure_outOf_bound CA)
    have hδ0 : 0 ≤ δ :=
      le_of_lt (lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ)
    have hsc0 : 0 ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
    nlinarith
  · intro CA e hBad
    by_cases htarget :
        projection.projectionFailure CA e ∨ satisfaction.satisfactionFailure CA e
    · exact Or.inl htarget
    · rw [not_or] at htarget
      obtain ⟨hNotProjection, hNotSatisfaction⟩ := htarget
      obtain ⟨i0, hi0, hcandidate, hInnerRead⟩ :=
        projection.projection_good CA e hBad.1 hNotProjection
      obtain ⟨j0, hj0, hOuterSat⟩ :=
        satisfaction.satisfaction_good CA e i0 hBad.1 hNotSatisfaction hi0
          hcandidate hInnerRead
      refine Or.inr ⟨i0, hi0, j0, hj0, ?_⟩
      refine ⟨hOuterSat, ?_⟩
      intro fout hfout hOuterRead
      have hComposedRead :
          (section16ComposedEvalGraph input geom tupleD).EdgeReadsUnder CA CB e fout :=
        readBridge CA e i0 fout (satisfaction.CAoutOf CA j0) hInnerRead hOuterRead
      have hfoutMem :
          fout ∈ section16ComposedMessages input geom tupleD dflt CB hδ hδ1 hδout hδout1 := by
        unfold section16ComposedMessages
        rw [List.mem_flatMap]
        exact ⟨i0, hi0, hfout⟩
      exact hBad.2 fout hfoutMem hComposedRead

/-- **§16 soundness core from Proposition 16.2.**  Given the target outer-assignment
cover, the composed list-decoding law follows by: (1) the explicit product
message list, (2) the Prop-16.2 residual bound, (3) the outer list-decoding union
over `(i₀,j₀)`, and (4) the `l_in·l_in*·δ_out ≤ 2δ` absorption. -/
theorem section16_soundnessCore (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.numeric.inner.sourceDomain.Decoded)
    (CB : (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Decoded)
    {δ : ℝ} (hδ : (section16ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδout : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).quality.deltaMin
      ≤ section16OuterThreshold input δ)
    (hδout1 : section16OuterThreshold input δ < 1)
    (cover : Section16Prop162Cover input geom tupleD dflt CB hδ hδ1 hδout hδout1) :
    ∃ messages : List geom.composedDomain.Decoded,
      (messages.length : ℝ) ≤ (section16ComposedQuality input).listMax.bound δ ∧
        ∀ CA : (section16ComposedGraph input geom tupleD).A →
            (section16ComposedSigmaA input geom).Decoded,
          @Probability.eventProb (section16ComposedGraph input geom tupleD).Edge
              (section16ComposedGraph input geom tupleD).fintypeEdge
            (fun e =>
              (section16ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e ∧
                ∀ f, f ∈ messages →
                  ¬ (section16ComposedEvalGraph input geom tupleD).EdgeReadsUnder CA CB e f)
            ≤ section16ComposedSoundnessConstant input geom tupleD * δ := by
  classical
  refine ⟨section16ComposedMessages input geom tupleD dflt CB hδ hδ1 hδout hδout1,
    section16ComposedMessages_length_le input geom tupleD dflt CB hδ hδ1 hδout hδout1, ?_⟩
  intro CA
  refine le_trans (Probability.eventProb_mono (cover.bad_subset CA)) ?_
  refine le_trans (Probability.eventProb_or_le _ _) ?_
  have hU := cover.targetFailure_bound CA
  have hV := section16_VBound input geom tupleD dflt CB hδ hδ1 hδout hδout1 (cover.CAoutOf CA)
  refine le_trans (add_le_add hU hV) (le_of_eq ?_)
  unfold section16ComposedSoundnessConstant
  ring

/-- The inner left-encoder assignment chosen by the ordinary encoding property
of the inner RM-RPR instance at `b_out`, applied to the §16 codeword associated
with `b_out`. -/
noncomputable def section16InnerCompletenessCA (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B) :
    (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.A →
      (section16InnerInstanceAt input geom tupleD b_out).SigmaA.Encoded :=
  Classical.choose
    ((section16InnerInstanceAt input geom tupleD b_out).encoding
      (geom.innerCodeword f (geom.outerTuple tupleD) b_out))

/-- The inner right-encoder assignment chosen together with
`section16InnerCompletenessCA`. -/
noncomputable def section16InnerCompletenessCB (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B) :
    (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.B →
      input.numeric.inner.targetDomain.Encoded :=
  Classical.choose
    (Classical.choose_spec
      ((section16InnerInstanceAt input geom tupleD b_out).encoding
        (geom.innerCodeword f (geom.outerTuple tupleD) b_out)))

/-- The selected inner encoders satisfy and read the selected §16 codeword. -/
theorem section16InnerCompleteness_spec (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (e_in : (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.Edge) :
    (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.SatisfiesEdgeUnder
        (fun a => FunctionDomain.encodedToDecoded
          (section16InnerInstanceAt input geom tupleD b_out).SigmaA
          (section16InnerCompletenessCA input geom tupleD f b_out a))
        (fun b => FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain
          (section16InnerCompletenessCB input geom tupleD f b_out b))
        e_in ∧
      (section16InnerInstanceAt input geom tupleD b_out).evalGraph.EdgeReadsUnder
        (fun a => FunctionDomain.encodedToDecoded
          (section16InnerInstanceAt input geom tupleD b_out).SigmaA
          (section16InnerCompletenessCA input geom tupleD f b_out a))
        (fun b => FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain
          (section16InnerCompletenessCB input geom tupleD f b_out b))
        e_in
        (FunctionDomain.encodedToDecoded input.numeric.inner.sourceDomain
          (geom.innerCodeword f (geom.outerTuple tupleD) b_out)) := by
  exact
    Classical.choose_spec
      (Classical.choose_spec
        ((section16InnerInstanceAt input geom tupleD b_out).encoding
          (geom.innerCodeword f (geom.outerTuple tupleD) b_out))) e_in

/-- The composed encoded left assignment from the §16 encoding proof.  For the
outgoing slot `i`, use the inner left encoder for the codeword attached to the
`i`-th outgoing outer edge's right endpoint, then transport the concrete encoded
inner left label to the uniform `Σ_{A_in,enc}` carrier. -/
noncomputable def section16CompletenessCA (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded) :
    (section16ComposedGraph input geom tupleD).A →
      (section16ComposedSigmaA input geom).Encoded :=
  fun a =>
    ⟨fun p =>
      let e_out := ((geom.outEdges (geom.outerTuple tupleD) a.1) p.1).1
      let b_out :=
        (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
      let tupleIn := section16QueriedPoints input geom tupleD b_out
      let a_in := (geom.innerAEquiv tupleIn).symm a.2
      (input.numeric.inner.uniform.sigmaAEncodedEquiv tupleIn
        (section16InnerCompletenessCA input geom tupleD f b_out a_in)).1 p.2,
    fun i =>
      let e_out := ((geom.outEdges (geom.outerTuple tupleD) a.1) i).1
      let b_out :=
        (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
      let tupleIn := section16QueriedPoints input geom tupleD b_out
      let a_in := (geom.innerAEquiv tupleIn).symm a.2
      (input.numeric.inner.uniform.sigmaAEncodedEquiv tupleIn
        (section16InnerCompletenessCA input geom tupleD f b_out a_in)).2⟩

/-- The composed encoded right assignment from the §16 encoding proof. -/
noncomputable def section16CompletenessCB (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded) :
    (section16ComposedGraph input geom tupleD).B →
      input.numeric.inner.targetDomain.Encoded :=
  fun b =>
    let tupleIn := section16QueriedPoints input geom tupleD b.1
    section16InnerCompletenessCB input geom tupleD f b.1
      ((geom.innerBEquiv tupleIn).symm b.2)

/-- Decoding the composed completeness `CA` and restricting to an outgoing
outer-edge slot gives the corresponding concrete inner left encoder, transported
through the uniform `Σ_{A_in}` decoded equivalence. -/
theorem section16CompletenessCA_restrict (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (a_in : geom.innerA)
    (i_out : Fin input.numeric.outer.params.degLeft) :
    let e_out := ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1
    let b_out :=
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
    let tupleIn := section16QueriedPoints input geom tupleD b_out
    section16RestrictSigmaA input geom
        (FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom)
          (section16CompletenessCA input geom tupleD f (a_out, a_in)))
        i_out =
      geom.innerSigmaAEquiv tupleIn
        (FunctionDomain.encodedToDecoded
          (section16InnerInstanceAt input geom tupleD b_out).SigmaA
          (section16InnerCompletenessCA input geom tupleD f b_out
            ((geom.innerAEquiv tupleIn).symm a_in))) := by
  dsimp [section16RestrictSigmaA, section16CompletenessCA]
  apply Subtype.ext
  funext p
  exact congrFun
    (congrArg Subtype.val
      (input.numeric.inner.uniform.sigmaAEncodedEquiv_decoded
        (section16QueriedPoints input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
            ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1))
        (section16InnerCompletenessCA input geom tupleD f
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
            ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1)
          ((geom.innerAEquiv
              (section16QueriedPoints input geom tupleD
                ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
                  ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1))).symm a_in))))
    p

/-- Decoding the composed completeness `CB` at `(b_out,b_in)` gives the concrete
inner right encoder selected for `b_out`, with `b_in` transported from the
uniform right-vertex carrier. -/
theorem section16CompletenessCB_apply (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (b_in : geom.innerB) :
    let tupleIn := section16QueriedPoints input geom tupleD b_out
    FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain
        (section16CompletenessCB input geom tupleD f (b_out, b_in)) =
      FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain
        (section16InnerCompletenessCB input geom tupleD f b_out
          ((geom.innerBEquiv tupleIn).symm b_in)) := by
  rfl

/-- Projection part of the §16 completeness edge check. -/
theorem section16Completeness_projection (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded)
    (e : (section16ComposedGraph input geom tupleD).Edge) :
    (section16ComposedGraph input geom tupleD).proj
        ((section16ComposedGraph input geom tupleD).left e)
        (FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom)
          (section16CompletenessCA input geom tupleD f
            ((section16ComposedGraph input geom tupleD).left e)))
        ((section16ComposedGraph input geom tupleD).label e) =
      FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain
        (section16CompletenessCB input geom tupleD f
          ((section16ComposedGraph input geom tupleD).right e)) := by
  classical
  rcases e with ⟨e_out, e_in⟩
  let b_out :=
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
  let tupleIn := section16QueriedPoints input geom tupleD b_out
  have hspec := section16InnerCompleteness_spec input geom tupleD f b_out e_in
  have hindex :
      (geom.outEdges (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out))
          (section16OuterEdgeIndex input geom tupleD e_out) = ⟨e_out, rfl⟩ := by
    unfold section16OuterEdgeIndex
    exact Equiv.apply_symm_apply _ _
  have hrestrict := section16CompletenessCA_restrict input geom tupleD f
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out)
    (geom.innerAEquiv tupleIn
      ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in))
    (section16OuterEdgeIndex input geom tupleD e_out)
  have hcb := section16CompletenessCB_apply input geom tupleD f b_out
    (geom.innerBEquiv tupleIn
      ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.right e_in))
  have hprojUniform := geom.innerProj_uniform tupleIn
    ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)
    (FunctionDomain.encodedToDecoded (section16InnerInstance input geom tupleD e_out).SigmaA
      (section16InnerCompletenessCA input geom tupleD f b_out
        ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in)))
    ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)
  dsimp [section16ComposedGraph, section16ComposedEvalGraph]
  rw [hindex] at hrestrict
  rw [hrestrict]
  have ha : (geom.innerAEquiv (section16QueriedPoints input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          e_out))).symm ((geom.innerAEquiv (section16QueriedPoints input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          e_out))) ((section16InnerInstanceAt input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          e_out)).evalGraph.base.graph.left e_in)) =
      (section16InnerInstanceAt input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          e_out)).evalGraph.base.graph.left e_in := Equiv.symm_apply_apply _ _
  have hb : (geom.innerBEquiv (section16QueriedPoints input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          e_out))).symm ((geom.innerBEquiv (section16QueriedPoints input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          e_out))) ((section16InnerInstanceAt input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          e_out)).evalGraph.base.graph.right e_in)) =
      (section16InnerInstanceAt input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          e_out)).evalGraph.base.graph.right e_in := Equiv.symm_apply_apply _ _
  simp [b_out, tupleIn, section16InnerInstance, ha, hb] at hcb hprojUniform ⊢
  rw [hcb, ← hprojUniform]
  exact hspec.1.2

/-- Reading part of the §16 completeness edge check. -/
theorem section16Completeness_reads (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded)
    (e : (section16ComposedEvalGraph input geom tupleD).graph.Edge) :
    (section16ComposedEvalGraph input geom tupleD).EdgeReadsUnder
        (fun a => FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom)
          (section16CompletenessCA input geom tupleD f a))
        (fun b => FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain
          (section16CompletenessCB input geom tupleD f b))
        e
        (FunctionDomain.encodedToDecoded geom.composedDomain f) := by
  classical
  rcases e with ⟨e_out, e_in⟩
  let b_out :=
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
  let tupleIn := section16QueriedPoints input geom tupleD b_out
  let b_in :=
    (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.right e_in
  have hspec := section16InnerCompleteness_spec input geom tupleD f b_out e_in
  have hcb := section16CompletenessCB_apply input geom tupleD f b_out
    (geom.innerBEquiv tupleIn b_in)
  simp [tupleIn] at hcb
  have hbcollapse : (geom.innerBEquiv (section16QueriedPoints input geom tupleD b_out)).symm
      ((geom.innerBEquiv (section16QueriedPoints input geom tupleD b_out)) b_in) = b_in :=
    Equiv.symm_apply_apply _ _
  rw [hbcollapse] at hcb
  have hInnerReads :
      ∀ q : Fin input.numeric.outer.tupleArity,
        (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.eval b_in
            (FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain
              (section16InnerCompletenessCB input geom tupleD f b_out b_in))
            (section16VertexSlot input q) =
          (FunctionDomain.encodedToDecoded input.numeric.inner.sourceDomain
              (geom.innerCodeword f (geom.outerTuple tupleD) b_out)).1
            (geom.innerSourceEquiv.symm
              (geom.targetEvalPoints (geom.outerTuple tupleD) b_out q)) := by
    unfold RightTuplePointEvaluationGraph.EdgeReadsUnder
      RightTuplePointEvaluationGraph.EdgeReads at hspec
    intro q
    have h := hspec.2.1 (section16VertexSlot input q)
    simpa [b_out, b_in, tupleIn, section16InnerInstance, section16InnerInstanceAt,
      section16QueriedPoints, section16VertexSlot] using h
  unfold RightComposableEvaluationGraph.EdgeReadsUnder
    RightComposableEvaluationGraph.EdgeReads
    RightComposableEvaluationGraph.VertexReads
  intro q
  simp [section16ComposedEvalGraph, section16ComposedGraph, section16ComposedTupleIndex,
    section16ComposedEval, section16InnerInstance, section16InnerInstanceAt]
  calc
    geom.composedValueEquiv
        ((section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.eval b_in
          (FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain
            (section16CompletenessCB input geom tupleD f
              (b_out, geom.innerBEquiv tupleIn b_in)))
          (section16VertexSlot input q))
        =
      geom.composedValueEquiv
        ((section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.eval b_in
          (FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain
            (section16InnerCompletenessCB input geom tupleD f b_out b_in))
          (section16VertexSlot input q)) := by
          rw [hcb]
    _ =
      geom.composedValueEquiv
        ((FunctionDomain.encodedToDecoded input.numeric.inner.sourceDomain
            (geom.innerCodeword f (geom.outerTuple tupleD) b_out)).1
          (geom.innerSourceEquiv.symm
            (geom.targetEvalPoints (geom.outerTuple tupleD) b_out q))) := by
          rw [hInnerReads q]
    _ = f.1 (tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.tupleIndex b_out)
        q) := by
          exact geom.reading_consistency f (geom.outerTuple tupleD) b_out q

/-- Inner-satisfaction part of the §16 completeness tree-SAT check. -/
theorem section16Completeness_innerSat_all (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (a_in : geom.innerA) :
    ∀ i_out : Fin input.numeric.outer.params.degLeft,
      let e_out := ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1
      let b_out :=
        (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
      section16InnerSatAt input geom tupleD b_out a_in
        (section16RestrictSigmaA input geom
          (FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom)
            (section16CompletenessCA input geom tupleD f (a_out, a_in)))
          i_out) := by
  classical
  intro i_out
  let e_out := ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1
  let b_out :=
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
  let tupleIn := section16QueriedPoints input geom tupleD b_out
  let a_in_concrete := (geom.innerAEquiv tupleIn).symm a_in
  have hfiber_nonempty :
      Nonempty {e_in : (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.Edge //
        (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.left e_in =
          a_in_concrete} := by
    have hcard :=
      input.numeric.inner.output_leftDegree_eq (section16QueriedPoints input geom tupleD b_out)
        a_in_concrete
    have hpos :
        0 < Fintype.card
          {e_in : (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.Edge //
            (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.left e_in =
              a_in_concrete} := by
      have hposFolded :
          0 < (input.numeric.inner.instanceOf
            (section16QueriedPoints input geom tupleD b_out)).evalGraph.base.graph.leftDegreeAt
              a_in_concrete := by
        rw [hcard]
        exact input.numeric.inner.params.degLeft_pos
      rw [ComposableConstraintGraph.leftDegreeAt, ← Nat.card_eq_fintype_card] at hposFolded
      rw [← Nat.card_eq_fintype_card]
      exact hposFolded
    exact Fintype.card_pos_iff.mp hpos
  let e_in := Classical.choice hfiber_nonempty
  have hleft :
      (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.left e_in.1 =
        a_in_concrete := e_in.2
  have hspec := section16InnerCompleteness_spec input geom tupleD f b_out e_in.1
  have hsatConcrete :
      (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.sat
        a_in_concrete
        (FunctionDomain.encodedToDecoded (section16InnerInstanceAt input geom tupleD b_out).SigmaA
          (section16InnerCompletenessCA input geom tupleD f b_out a_in_concrete)) := by
    simpa [hleft] using hspec.1.1
  have hrestrict := section16CompletenessCA_restrict input geom tupleD f a_out a_in i_out
  rw [hrestrict]
  have hs : (geom.innerSigmaAEquiv tupleIn).symm ((geom.innerSigmaAEquiv tupleIn)
      (FunctionDomain.encodedToDecoded (section16InnerInstanceAt input geom tupleD b_out).SigmaA
        (section16InnerCompletenessCA input geom tupleD f b_out a_in_concrete))) =
      FunctionDomain.encodedToDecoded (section16InnerInstanceAt input geom tupleD b_out).SigmaA
        (section16InnerCompletenessCA input geom tupleD f b_out a_in_concrete) :=
    Equiv.symm_apply_apply _ _
  simp only [e_out, b_out, tupleIn, a_in_concrete] at hs
  simpa [section16InnerSatAt, section16InnerSigmaAAt, a_in_concrete, tupleIn, hs]
    using hsatConcrete

/-- Path-evaluation part of the §16 completeness tree-SAT check. -/
theorem section16Completeness_pathEval (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (a_in : geom.innerA)
    (i_out : Fin input.numeric.outer.params.degLeft)
    (xi_in : geom.innerOmega)
    (h : Fin input.numeric.outer.params.depth) :
    section16ComposedPathEval input geom tupleD (a_out, a_in)
        (FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom)
          (section16CompletenessCA input geom tupleD f (a_out, a_in)))
        i_out xi_in h =
      geom.innerValueEquiv
        ((FunctionDomain.encodedToDecoded input.numeric.inner.sourceDomain
            (geom.innerCodeword f (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
                ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1))).1
          (geom.edgeQueriedPoint (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
              ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1)
            (geom.edgePathSlot (geom.outerTuple tupleD)
              ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1 h))) := by
  classical
  let e_out := ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1
  let b_out :=
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
  let tupleIn := section16QueriedPoints input geom tupleD b_out
  let a_in_concrete := (geom.innerAEquiv tupleIn).symm a_in
  let e_in := input.numeric.inner.uniform.outEdgeOfLabel tupleIn a_in_concrete xi_in
  let slot := section16EdgeSlot input (geom.edgePathSlot (geom.outerTuple tupleD) e_out h)
  have hleft := input.numeric.inner.uniform.outEdgeOfLabel_left tupleIn a_in_concrete xi_in
  have hlabel := input.numeric.inner.uniform.outEdgeOfLabel_label tupleIn a_in_concrete xi_in
  have hspec := section16InnerCompleteness_spec input geom tupleD f b_out e_in
  have hrestrict := section16CompletenessCA_restrict input geom tupleD f a_out a_in i_out
  have hprojUniform := geom.innerProj_uniform tupleIn a_in_concrete
    (FunctionDomain.encodedToDecoded (section16InnerInstanceAt input geom tupleD b_out).SigmaA
      (section16InnerCompletenessCA input geom tupleD f b_out a_in_concrete))
    ((section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.label e_in)
  have hproj :
      geom.innerProj a_in
          (section16RestrictSigmaA input geom
            (FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom)
              (section16CompletenessCA input geom tupleD f (a_out, a_in)))
            i_out)
          xi_in =
        FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain
          (section16InnerCompletenessCB input geom tupleD f b_out
            ((section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.right e_in)) := by
    have hleftAt :
        (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.left e_in =
          a_in_concrete := by
      simpa [section16InnerInstanceAt, tupleIn] using hleft
    have hlabelRaw :
        (geom.innerLabelEquiv (section16QueriedPoints input geom tupleD b_out))
            ((input.numeric.inner.instanceOf
              (section16QueriedPoints input geom tupleD b_out)).evalGraph.base.graph.label e_in) =
          xi_in := by
      simpa [tupleIn] using hlabel
    have hprojUniformAt := hprojUniform
    simp [section16InnerInstanceAt, tupleIn] at hprojUniformAt
    have hprojConcrete := hspec.1.2
    rw [hleftAt] at hprojConcrete
    simp [section16InnerInstanceAt] at hprojConcrete
    rw [hprojUniformAt] at hprojConcrete
    rw [hlabelRaw] at hprojConcrete
    simpa [section16InnerInstanceAt, e_out, b_out, tupleIn, a_in_concrete, hrestrict]
      using hprojConcrete
  have hslotRead :
      geom.innerEvalAtSlot tupleIn
          (geom.innerProj a_in
            (section16RestrictSigmaA input geom
              (FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom)
                (section16CompletenessCA input geom tupleD f (a_out, a_in)))
              i_out)
            xi_in)
          slot =
        (FunctionDomain.encodedToDecoded input.numeric.inner.sourceDomain
            (geom.innerCodeword f (geom.outerTuple tupleD) b_out)).1
          (geom.edgeQueriedPoint (geom.outerTuple tupleD) b_out
            (geom.edgePathSlot (geom.outerTuple tupleD) e_out h)) := by
    rw [hproj]
    rw [geom.innerEvalAtSlot_eq tupleIn
      ((section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.right e_in)
      (FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain
        (section16InnerCompletenessCB input geom tupleD f b_out
          ((section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.right e_in)))
      slot]
    unfold RightTuplePointEvaluationGraph.EdgeReadsUnder
      RightTuplePointEvaluationGraph.EdgeReads at hspec
    have hread := hspec.2.1 slot
    simpa [tupleIn, slot, section16QueriedPoints, section16EdgeSlot,
      section16InnerInstanceAt] using hread
  unfold section16ComposedPathEval
  simp [e_out, b_out, tupleIn, slot, hslotRead]

/-- Leaf-point part of the §16 completeness tree-SAT check. -/
theorem section16Completeness_leafPointEval (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (a_in : geom.innerA)
    (i_out : Fin input.numeric.outer.params.degLeft) :
    section16ComposedLeafPointEval input geom tupleD (a_out, a_in)
        (FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom)
          (section16CompletenessCA input geom tupleD f (a_out, a_in)))
        i_out =
      geom.innerValueEquiv
        ((FunctionDomain.encodedToDecoded input.numeric.inner.sourceDomain
            (geom.innerCodeword f (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
                ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1))).1
          (geom.innerPointAssoc a_in)) := by
  classical
  let e_out := ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1
  let b_out :=
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
  let tupleIn := section16QueriedPoints input geom tupleD b_out
  let a_in_concrete := (geom.innerAEquiv tupleIn).symm a_in
  have hfiber_nonempty :
      Nonempty {e_in : (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.Edge //
        (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.left e_in =
          a_in_concrete} := by
    have hcard :=
      input.numeric.inner.output_leftDegree_eq (section16QueriedPoints input geom tupleD b_out)
        a_in_concrete
    have hpos :
        0 < Fintype.card
          {e_in : (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.Edge //
            (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.left e_in =
              a_in_concrete} := by
      have hposFolded :
          0 < (input.numeric.inner.instanceOf
            (section16QueriedPoints input geom tupleD b_out)).evalGraph.base.graph.leftDegreeAt
              a_in_concrete := by
        rw [hcard]
        exact input.numeric.inner.params.degLeft_pos
      rw [ComposableConstraintGraph.leftDegreeAt, ← Nat.card_eq_fintype_card] at hposFolded
      rw [← Nat.card_eq_fintype_card]
      exact hposFolded
    exact Fintype.card_pos_iff.mp hpos
  let e_in := Classical.choice hfiber_nonempty
  have hleft :
      (section16InnerInstanceAt input geom tupleD b_out).evalGraph.base.graph.left e_in.1 =
        a_in_concrete := e_in.2
  have hspec := section16InnerCompleteness_spec input geom tupleD f b_out e_in.1
  have hrestrict := section16CompletenessCA_restrict input geom tupleD f a_out a_in i_out
  have hsigma :
      section16InnerSigmaAAt input geom tupleD b_out
          (section16RestrictSigmaA input geom
            (FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom)
              (section16CompletenessCA input geom tupleD f (a_out, a_in)))
            i_out) =
        FunctionDomain.encodedToDecoded (section16InnerInstanceAt input geom tupleD b_out).SigmaA
          (section16InnerCompletenessCA input geom tupleD f b_out a_in_concrete) := by
    unfold section16InnerSigmaAAt
    rw [hrestrict]
    simp [e_out, b_out, tupleIn, a_in_concrete]
    exact Equiv.symm_apply_apply _ _
  have hpointAt :
      (section16InnerInstanceAt input geom tupleD b_out).evalGraph.point a_in_concrete =
        geom.innerPointAssoc a_in := by
    calc
      (section16InnerInstanceAt input geom tupleD b_out).evalGraph.point a_in_concrete
          = geom.innerPointAssoc (geom.innerAEquiv tupleIn a_in_concrete) := by
            simpa [section16InnerInstanceAt, tupleIn] using
              geom.innerPointAssoc_uniform tupleIn a_in_concrete
      _ = geom.innerPointAssoc a_in := by
            simp [a_in_concrete]
  have hpointRead :
      (section16InnerInstanceAt input geom tupleD b_out).evalGraph.evalPoint a_in_concrete
          (section16InnerSigmaAAt input geom tupleD b_out
            (section16RestrictSigmaA input geom
              (FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom)
                (section16CompletenessCA input geom tupleD f (a_out, a_in)))
              i_out)) =
        (FunctionDomain.encodedToDecoded input.numeric.inner.sourceDomain
            (geom.innerCodeword f (geom.outerTuple tupleD) b_out)).1
          (geom.innerPointAssoc a_in) := by
    unfold RightTuplePointEvaluationGraph.EdgeReadsUnder
      RightTuplePointEvaluationGraph.EdgeReads at hspec
    have hp := hspec.2.2
    rw [hleft] at hp
    rw [hsigma]
    rw [hp]
    rw [hpointAt]
  unfold section16ComposedLeafPointEval
  simp [e_out, b_out, tupleIn, a_in_concrete, hpointRead]

/-- Satisfaction part of the §16 completeness edge check. -/
theorem section16Completeness_sat (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point)
    (f : geom.composedDomain.Encoded)
    (a : (section16ComposedGraph input geom tupleD).A) :
    (section16ComposedGraph input geom tupleD).sat a
      (FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom)
        (section16CompletenessCA input geom tupleD f a)) := by
  classical
  rcases a with ⟨a_out, a_in⟩
  change section16ComposedSat input geom tupleD (a_out, a_in)
    (FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom)
      (section16CompletenessCA input geom tupleD f (a_out, a_in)))
  unfold section16ComposedSat
  constructor
  · exact section16Completeness_innerSat_all input geom tupleD f a_out a_in
  · rcases geom.satisfaction_consistency f (geom.outerTuple tupleD) a_out a_in with
      ⟨nodeVal, hpath, hleaf⟩
    refine ⟨nodeVal, ?_, ?_⟩
    · intro i_out xi_in h
      calc
        section16ComposedPathEval input geom tupleD (a_out, a_in)
            ((section16ComposedSigmaA input geom).encodedToDecoded
              (section16CompletenessCA input geom tupleD f (a_out, a_in)))
            i_out xi_in h
            =
          geom.innerValueEquiv
            ((input.numeric.inner.sourceDomain.encodedToDecoded
                (geom.innerCodeword f (geom.outerTuple tupleD)
                  ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
                    ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1))).1
              (geom.edgeQueriedPoint (geom.outerTuple tupleD)
                ((input.numeric.outer.instanceOf
                  (geom.outerTuple tupleD)).evalGraph.graph.right
                    ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1)
                (geom.edgePathSlot (geom.outerTuple tupleD)
                  ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1 h))) :=
            section16Completeness_pathEval input geom tupleD f a_out a_in i_out xi_in h
        _ = nodeVal
            ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).nodeAt
              (section16OuterLeafAtIndex input geom tupleD a_out i_out)
              ⟨h.1, by
                rw [input.outerTree.treeShape_depth_eq (geom.outerTuple tupleD) a_out]
                exact Nat.lt_succ_of_lt h.2⟩) := by
            simpa [section16OuterLeafAtIndex] using hpath i_out xi_in h
    · intro i_out
      calc
        section16ComposedLeafPointEval input geom tupleD (a_out, a_in)
            ((section16ComposedSigmaA input geom).encodedToDecoded
              (section16CompletenessCA input geom tupleD f (a_out, a_in)))
            i_out
            =
          geom.innerValueEquiv
            ((input.numeric.inner.sourceDomain.encodedToDecoded
                (geom.innerCodeword f (geom.outerTuple tupleD)
                  ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
                    ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1))).1
              (geom.innerPointAssoc a_in)) :=
            section16Completeness_leafPointEval input geom tupleD f a_out a_in i_out
        _ = nodeVal
            ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).nodeAt
              (section16OuterLeafAtIndex input geom tupleD a_out i_out)
              ⟨(input.outerTree.treeShape (geom.outerTuple tupleD) a_out).depth,
                Nat.lt_succ_self _⟩) := by
            simpa [section16OuterLeafAtIndex] using hleaf i_out

/--
**Encoding / completeness for the §16 composed reader.**

The composed assignments are the explicit `section16CompletenessCA/CB` above.
The proof is the paper's direct encoding verification: inner encoding gives
projection/read facts inside each `G_in^{b_out}`, while
`Section16Geometry.reading_consistency` and
`Section16Geometry.satisfaction_consistency` tie those inner codewords back to
the outer codeword and tree.
-/
theorem section16_completeness (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point) :
    ∀ f : geom.composedDomain.Encoded,
      ∃ (CA : (section16ComposedEvalGraph input geom tupleD).graph.A →
          (section16ComposedSigmaA input geom).Encoded)
        (CB : (section16ComposedEvalGraph input geom tupleD).graph.B →
          input.numeric.inner.targetDomain.Encoded),
        ∀ e : (section16ComposedEvalGraph input geom tupleD).graph.Edge,
          (section16ComposedEvalGraph input geom tupleD).graph.SatisfiesEdgeUnder
              (fun a => FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom) (CA a))
              (fun b => FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain (CB b)) e ∧
            (section16ComposedEvalGraph input geom tupleD).EdgeReadsUnder
              (fun a => FunctionDomain.encodedToDecoded (section16ComposedSigmaA input geom) (CA a))
              (fun b => FunctionDomain.encodedToDecoded input.numeric.inner.targetDomain (CB b)) e
              (FunctionDomain.encodedToDecoded geom.composedDomain f) := by
  classical
  intro f
  refine ⟨section16CompletenessCA input geom tupleD f,
    section16CompletenessCB input geom tupleD f, ?_⟩
  intro e
  constructor
  · unfold ComposableConstraintGraph.SatisfiesEdgeUnder ComposableConstraintGraph.SatisfiesEdge
    constructor
    · exact section16Completeness_sat input geom tupleD f
        ((section16ComposedGraph input geom tupleD).left e)
    · exact section16Completeness_projection input geom tupleD f e
  · exact section16Completeness_reads input geom tupleD f e

/--
**The composed RM-RR reader for a fixed tuple** (the §16 analog of
`section18ComposedEdgeReadingLDRC`): the stitched composed graph
`section16ComposedEvalGraph` with the composed left alphabet
`section16ComposedSigmaA`, target `D₂ = inner.target`, the Lemma 16.1
quality, the explicit encoding theorem above, and the soundness law assembled
from the named §16 paper lemmas above. -/
def section16ComposedReader (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point) :
    RightReaderLDRC geom.composedDomain input.numeric.inner.targetDomain
      input.numeric.outer.tupleArity input.numeric.outer.tupleCount tupleD where
  SigmaA := section16ComposedSigmaA input geom
  evalGraph := section16ComposedEvalGraph input geom tupleD
  quality := section16ComposedQuality input
  soundnessConstant := section16ComposedSoundnessConstant input geom tupleD
  soundnessConstant_pos := section16ComposedSoundnessConstant_pos input geom tupleD
  encoding := section16_completeness input geom tupleD
  listDecoding := by
    intro CB δ hδ hδ1
    have := geom.innerSourceDecodedNonempty
    let dflt : input.numeric.inner.sourceDomain.Decoded := Classical.arbitrary _
    let hδout := section16_outerThreshold_admissible input geom tupleD hδ hδ1
    let hδout1 := section16OuterThreshold_lt_one input
      (lt_of_lt_of_le (section16ComposedQuality input).deltaMin_pos hδ) hδ1
    let projection := section16_prop163ProjectionFamily input geom tupleD dflt CB hδ hδ1
    let satisfaction := section16_prop164SatisfactionStep input geom tupleD dflt CB hδ hδ1 projection
    let cover :=
      section16_prop162Cover_of_prop163_prop164 input geom tupleD dflt CB hδ hδ1
        hδout hδout1 projection satisfaction
        (section16_readBridge input geom tupleD dflt CB hδ hδ1)
    exact section16_soundnessCore input geom tupleD dflt CB hδ hδ1
      hδout hδout1 cover

/-- The diagonal of two triples is bounded by the product of their sums:
`a·x + b·y + c·z ≤ (a+b+c)·(x+y+z)`.  The arithmetic backbone of the composed
graph-size bound. -/
theorem section16_diag_le_prod (a b c x y z : ℕ) :
    a * x + b * y + c * z ≤ (a + b + c) * (x + y + z) := by
  nlinarith [Nat.zero_le a, Nat.zero_le b, Nat.zero_le c,
    Nat.zero_le x, Nat.zero_le y, Nat.zero_le z]

/-- **Product graph-size bound**: `|A|+|B|+|E| ≤
size_out · size_in`.  The composed size `|A_out|·|A_in| + |B_out|·|B_in| +
|E_out|·|E_in|` is the diagonal of the outer × inner marginal sums, each bounded
by the outer/inner `output_size_le`. -/
theorem section16_composedGraphSize_le (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      geom.composedDomain.Point) :
    RightReaderLDRC.graphSize (section16ComposedReader input geom tupleD)
      ≤ input.numeric.outer.params.size * input.numeric.inner.params.size := by
  classical
  have := geom.innerPointNonempty
  let := geom.innerAFintype
  let := geom.innerBFintype
  set Gout := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph with hGout
  -- inner size bound at a representative inner tuple:
  -- |A_in| + |B_in| + |A_in|·degLeft_in ≤ inner.size, transported across the equivs.
  set t_in : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point :=
    fun _ _ => Classical.arbitrary _ with ht_in
  have hAeq : @Fintype.card geom.innerA geom.innerAFintype
      = Fintype.card (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.A :=
    (Fintype.card_congr (geom.innerAEquiv t_in)).symm
  have hBeq : @Fintype.card geom.innerB geom.innerBFintype
      = Fintype.card (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.B :=
    (Fintype.card_congr (geom.innerBEquiv t_in)).symm
  have hInnerEdge : Fintype.card (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.Edge
      = Fintype.card (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.A
        * input.numeric.inner.params.degLeft := by
    have hfib : Fintype.card (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.Edge
        = Fintype.card (Σ a_in : (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.A,
            {e : (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.Edge //
              (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.left e = a_in}) :=
      (Fintype.card_congr
        (Equiv.sigmaFiberEquiv
          (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.left)).symm
    rw [hfib, Fintype.card_sigma]
    have hinner : ∀ a_in : (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.A,
        Fintype.card {e : (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.Edge //
          (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.left e = a_in}
          = input.numeric.inner.params.degLeft := fun a_in =>
      input.numeric.inner.output_leftDegree_eq _ a_in
    rw [Finset.sum_congr rfl (fun a_in _ => hinner a_in), Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  have hInner : @Fintype.card geom.innerA geom.innerAFintype
      + @Fintype.card geom.innerB geom.innerBFintype
      + @Fintype.card geom.innerA geom.innerAFintype * input.numeric.inner.params.degLeft
      ≤ input.numeric.inner.params.size := by
    have h := input.numeric.inner.output_size_le t_in
    rw [RightPointReaderLDRC.graphSize] at h
    rw [hAeq, hBeq]
    calc Fintype.card (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.A
          + Fintype.card (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.B
          + Fintype.card (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.A
            * input.numeric.inner.params.degLeft
        = Fintype.card (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.A
          + Fintype.card (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.B
          + Fintype.card (input.numeric.inner.instanceOf t_in).evalGraph.base.graph.Edge := by
          rw [hInnerEdge]
      _ ≤ input.numeric.inner.params.size := h
  -- outer size bound
  have hOuter : Fintype.card Gout.graph.A + Fintype.card Gout.graph.B
      + Fintype.card Gout.graph.Edge ≤ input.numeric.outer.params.size := by
    have h := input.numeric.outer.output_size_le (geom.outerTuple tupleD)
    rwa [RightReaderLDRC.graphSize] at h
  -- composed edge card: |E_out| · (|A_in|·degLeft_in)
  have hEdgeCard :
      @Fintype.card (section16ComposedEvalGraph input geom tupleD).graph.Edge
          (section16ComposedEvalGraph input geom tupleD).graph.fintypeEdge
        = Fintype.card Gout.graph.Edge
          * (@Fintype.card geom.innerA geom.innerAFintype * input.numeric.inner.params.degLeft) := by
    let : ∀ e_out : Gout.graph.Edge,
        Fintype (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge :=
      fun e_out => (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
    have hfib : @Fintype.card (section16ComposedEvalGraph input geom tupleD).graph.Edge
          (section16ComposedEvalGraph input geom tupleD).graph.fintypeEdge
        = Fintype.card (Σ e_out : Gout.graph.Edge,
            (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge) :=
      rfl
    rw [hfib, Fintype.card_sigma]
    have hper : ∀ e_out : Gout.graph.Edge,
        Fintype.card (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge
          = @Fintype.card geom.innerA geom.innerAFintype * input.numeric.inner.params.degLeft := by
      intro e_out
      rw [section16_innerEdgeCard input geom tupleD e_out]
      congr 1
      exact (Fintype.card_congr (geom.innerAEquiv
        (section16QueriedPoints input geom tupleD (Gout.graph.right e_out))))
    rw [Finset.sum_congr rfl (fun e_out _ => hper e_out), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Nat.mul_comm]
  -- assemble: composed size = |A_out|·|A_in| + |B_out|·|B_in| + |E_out|·(|A_in|·degLeft_in)
  have hAcard : @Fintype.card (section16ComposedReader input geom tupleD).evalGraph.graph.A
        (section16ComposedReader input geom tupleD).evalGraph.graph.fintypeA
      = Fintype.card Gout.graph.A * @Fintype.card geom.innerA geom.innerAFintype :=
    Fintype.card_prod _ _
  have hBcard : @Fintype.card (section16ComposedReader input geom tupleD).evalGraph.graph.B
        (section16ComposedReader input geom tupleD).evalGraph.graph.fintypeB
      = Fintype.card Gout.graph.B * @Fintype.card geom.innerB geom.innerBFintype :=
    Fintype.card_prod _ _
  have hEcard : @Fintype.card (section16ComposedReader input geom tupleD).evalGraph.graph.Edge
        (section16ComposedReader input geom tupleD).evalGraph.graph.fintypeEdge
      = Fintype.card Gout.graph.Edge
          * (@Fintype.card geom.innerA geom.innerAFintype * input.numeric.inner.params.degLeft) :=
    hEdgeCard
  have hgs : RightReaderLDRC.graphSize (section16ComposedReader input geom tupleD)
      = Fintype.card Gout.graph.A * @Fintype.card geom.innerA geom.innerAFintype
        + Fintype.card Gout.graph.B * @Fintype.card geom.innerB geom.innerBFintype
        + Fintype.card Gout.graph.Edge
            * (@Fintype.card geom.innerA geom.innerAFintype * input.numeric.inner.params.degLeft) := by
    unfold RightReaderLDRC.graphSize
    rw [hAcard, hBcard, hEcard]
  rw [hgs]
  exact le_trans (section16_diag_le_prod _ _ _ _ _ _) (Nat.mul_le_mul hOuter hInner)

/-- The `k` target-domain vertex-query points of a composed right vertex `b =
⟨b_out, b_in⟩`: the inner RM-RPR Def-7.5(4) query points of the inner right
vertex `b_in` at the queried-points tuple of `b_out`, supplied by the inner
algorithm's `targetEvalPoints` field (not chosen by `Classical.choice`).  These are
exactly the points at which the composed right evaluator `section16ComposedEval`
reads the codeword (see `section16ComposedEval_targetEvalPoints`). -/
noncomputable def section16ComposedTargetEvalPoints (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b : (section16ComposedReader input geom tupleD).evalGraph.graph.B)
    (q : Fin input.numeric.outer.tupleArity) :
    input.numeric.inner.targetDomain.Point :=
  input.numeric.inner.targetEvalPoints
    (section16QueriedPoints input geom tupleD b.1)
    ((geom.innerBEquiv (section16QueriedPoints input geom tupleD b.1)).symm b.2)
    (section16VertexSlot input q)

/-- **The tuple-uniform outer geometry of the §16 composed RM-RR**, built
from the outer's own `outerUniform` (`input.numeric.outer.outerUniform`, on the
product's first component) and the §16 inner geometry (on the inner second
component).  The composed graph carriers are `A_out × A_in` / `B_out × B_in`, with the
reader-label set the tuple-independent product `Fin degLeft_out × Ω_in`, so:

* `A`/`B` are the uniform products `outer.outerUniform.A × innerA` / `… × innerB`;
* `aEquiv`/`bEquiv` are `(outer.outerUniform.aEquiv (outerTuple tupleD)).prodCongr (refl _)`;
* `labelEquiv` is the identity (the composed `Omega` is already uniform);
* `proj`/`proj_uniform` come from the composed graph's `proj` formula
  `innerProj a.2 (restrict σ ξ.1) ξ.2`, which is uniform in `tupleD` and so `rfl`.

It does not use the §13 composed per-label fiber regularity, which is not part of
`RMRROuterUniformStructure`. -/
def section16ComposedOuterUniform (input : Section16CompositionInput)
    (geom : Section16Geometry input) :
    RMRROuterUniformStructure geom.composedDomain input.numeric.inner.targetDomain
      input.numeric.outer.tupleArity input.numeric.outer.tupleCount
      (fun tupleD => section16ComposedReader input geom tupleD) where
  A := input.numeric.outer.outerUniform.A × geom.innerA
  B := input.numeric.outer.outerUniform.B × geom.innerB
  Omega := Fin input.numeric.outer.params.degLeft × geom.innerOmega
  fintypeA := by
    letI := input.numeric.outer.outerUniform.fintypeA
    letI := geom.innerAFintype
    infer_instance
  fintypeB := by
    letI := input.numeric.outer.outerUniform.fintypeB
    letI := geom.innerBFintype
    infer_instance
  fintypeOmega := by
    letI := geom.innerOmegaFintype
    infer_instance
  decEqA := by
    letI := input.numeric.outer.outerUniform.decEqA
    letI := geom.innerADecEq
    infer_instance
  decEqB := by
    letI := input.numeric.outer.outerUniform.decEqB
    letI := geom.innerBDecEq
    infer_instance
  decEqOmega := by
    letI := geom.innerUniform.decEqOmega
    infer_instance
  aEquiv := fun tupleD =>
    (input.numeric.outer.outerUniform.aEquiv (geom.outerTuple tupleD)).prodCongr
      (Equiv.refl geom.innerA)
  bEquiv := fun tupleD =>
    (input.numeric.outer.outerUniform.bEquiv (geom.outerTuple tupleD)).prodCongr
      (Equiv.refl geom.innerB)
  labelEquiv := fun _tupleD => Equiv.refl _
  proj := fun _tupleD a sigmaA xi =>
    geom.innerProj a.2 (section16RestrictSigmaA input geom sigmaA xi.1) xi.2
  proj_uniform := fun _tupleD _a _σ _ξ => rfl
  -- Def 7.5(4): the composed evaluator is the inner RM-RPR right evaluator carried
  -- across the composed value identification (paper step 7); the inner Def-7.5(4) law
  -- rewrites it to a read of the codeword at the inner query points, transported through the
  -- geometry's `targetValueEquiv`.  This is `section16ComposedEval_targetEvalPoints` inlined at
  -- the reader level (the algorithm-level theorem proves the same equation).
  targetEvalValueEquiv := fun _tupleD => geom.targetValueEquiv
  targetEvalPoints := fun tupleD b q =>
    section16ComposedTargetEvalPoints input geom tupleD b q
  eval_targetEvalPoints := fun tupleD b σ q => by
    show section16ComposedEval input geom tupleD b σ q =
      geom.targetValueEquiv (σ.1 (section16ComposedTargetEvalPoints input geom tupleD b q))
    unfold section16ComposedEval section16ComposedTargetEvalPoints
    show geom.composedValueEquiv
        ((input.numeric.inner.instanceOf
            (section16QueriedPoints input geom tupleD b.1)).evalGraph.base.eval
          ((geom.innerBEquiv (section16QueriedPoints input geom tupleD b.1)).symm b.2) σ
          (section16VertexSlot input q)) = _
    rw [input.numeric.inner.eval_targetEvalPoints
        (section16QueriedPoints input geom tupleD b.1)
        ((geom.innerBEquiv (section16QueriedPoints input geom tupleD b.1)).symm b.2)
        σ (section16VertexSlot input q)]
    rw [geom.targetValueEquiv_factors (section16QueriedPoints input geom tupleD b.1)
      (σ.1 (input.numeric.inner.targetEvalPoints
        (section16QueriedPoints input geom tupleD b.1)
        ((geom.innerBEquiv (section16QueriedPoints input geom tupleD b.1)).symm b.2)
        (section16VertexSlot input q)))]
    rfl

/-- The composed `RMRRConstructionAlgorithm`: concrete `source`/`target`,
`tupleArity`, `tupleCount`, `params` (§16 product bounds) and
`quality` (`δ_min = lemma161DeltaMin`, `l_max = lemma161ListMax`, so the output's
`deltaMin_eq`/`listMax_eq` are `rfl`); the per-tuple instance `instanceOf` is the
stitched `section16ComposedReader`. -/
def section16ComposedAlgorithm (input : Section16CompositionInput)
    (geom : Section16Geometry input) :
    RMRRConstructionAlgorithm where
  sourceDomain := geom.composedDomain
  targetDomain := input.numeric.inner.targetDomain
  source := input.numeric.outer.source
  target := input.numeric.inner.target
  tupleArity := input.numeric.outer.tupleArity
  tupleCount := input.numeric.outer.tupleCount
  params := section16ComposedParams input
  quality := section16ComposedQuality input
  soundnessConstant := section16ComposedAlgorithmSoundnessConstant input geom
  soundnessConstant_pos := section16ComposedAlgorithmSoundnessConstant_pos input geom
  instanceOf := fun tupleD => section16ComposedReader input geom tupleD
  outerUniform := section16ComposedOuterUniform input geom
  -- Def-7.5 B-vertex coherence for the composed RR.  The composed
  -- reader reduces `𝒟 ↦ 𝒟₂`, so its `targetDomain = inner.targetDomain` must be card-coherent
  -- with `target = inner.target`: `card inner.targetDomain.Point = inner.target.fieldCard ^
  -- inner.target.dimension`.  This is the inner algorithm's field
  -- `RMRPRConstructionAlgorithm.targetDomain_card_coherent`.  For the §9.2 inner construction
  -- it holds because the alphabet-materialization lift `substSigmaA_rmLeftPointReader` makes
  -- the switched RM-RPR's `targetDomain = uniform.sigmaA = RM(F, m̃, m̃, ⌊d'/((k+1)d)⌋)` match
  -- its dimension-`m̃` `target` profile.
  targetDomain_card_coherent := input.numeric.inner.targetDomain_card_coherent
  output_quality_eq := fun _ => rfl
  output_size_le := fun tupleD => section16_composedGraphSize_le input geom tupleD
  output_leftDegree_eq := fun tupleD a =>
    section16_composedLeftDegree input geom tupleD
      (show (section16ComposedGraph input geom tupleD).A from a)
  output_rightDegree_eq := fun tupleD b =>
    section16_composedRightDegree input geom tupleD
      (show (section16ComposedGraph input geom tupleD).B from b)
  output_soundnessConstant_le := fun tupleD =>
    section16ComposedSoundnessConstant_le_algorithm input geom tupleD

/-- The composed-graph leaf set `Ω = [degleft_out] × Ω_in` (paper step 5), exposed as the composed
reader's `Omega`.  This is exactly `(section16ComposedGraph …).Omega`, so `readerOmega` is the
identity. -/
abbrev section16ComposedReaderOmega (input : Section16CompositionInput)
    (geom : Section16Geometry input) : Type :=
  Fin input.numeric.outer.params.degLeft × geom.innerOmega

/-- `Fin degLeft_out` is nonempty (the outer left degree is positive). -/
instance section16OuterDegLeft_nonempty (input : Section16CompositionInput) :
    Nonempty (Fin input.numeric.outer.params.degLeft) :=
  Fin.pos_iff_nonempty.mp input.numeric.outer.params.degLeft_pos

/-- The composed leaf set `Ω = [degleft_out] × Ω_in` is finite. -/
instance section16ComposedReaderOmega_fintype (input : Section16CompositionInput)
    (geom : Section16Geometry input) : Fintype (section16ComposedReaderOmega input geom) := by
  dsimp [section16ComposedReaderOmega]
  letI := geom.innerOmegaFintype
  infer_instance

/-- The composed leaf set `Ω = [degleft_out] × Ω_in` is nonempty (the outer left
degree is positive and `Ω_in` is nonempty). -/
instance section16ComposedReaderOmega_nonempty (input : Section16CompositionInput)
    (geom : Section16Geometry input) : Nonempty (section16ComposedReaderOmega input geom) := by
  dsimp [section16ComposedReaderOmega]
  let := geom.innerOmegaNonempty
  exact ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩

/-! ### Label-fiber tree branch (paper step 8 `Ω_{ξ_out}`)

The composed satisfiability tree (paper step 8) extends the outer
tree `T_{a_out}` by one final level branched, at each outer leaf `ξ_out`, only over
the label fiber `Ω_{ξ_out} = {⟨i, ξ_in⟩ : label(outEdges a_out i) = ξ_out}`, not over
the full product `Fin degLeft × Ω_in`.  By the Def-7.5(2) labeling law (the constant
`outLabelMultiplicity` from `outLabelFiber_card`), every label `ξ_out` is carried by
exactly `outLabelMultiplicity` outgoing edges, so the fiber is regular: the final
branch type is the uniform `Fin outLabelMultiplicity × Ω_in`, with a per-`ξ_out`
bijection `Fin outLabelMultiplicity ≃ {i : label(outEdges i) = ξ_out}`.

This makes the recovered outgoing index node-determined: the parent outer leaf pins
`ξ_out`, and the fiber index pins which edge with that label it is.  The composed
path-eval is then a function of `(outer prefix, fiber index, ξ_in)`, which matches
paper step 8(c)'s same-label `b_out` consistency and gives both directions of the
`sat ↔ treeSat` equivalence. -/

/-- The label-fiber final-branch type (paper step 8 `Ω_{ξ_out}`, regular form): the
fiber-index `Fin outLabelMultiplicity` (WHICH of the `outLabelMultiplicity` outgoing
edges carrying the parent leaf label `ξ_out`) paired with the inner label `Ω_in`. -/
abbrev section16ComposedTreeBranch (input : Section16CompositionInput)
    (geom : Section16Geometry input) : Type :=
  Fin geom.outLabelMultiplicity × geom.innerOmega

/-- The label-fiber branch is finite. -/
instance section16ComposedTreeBranch_fintype (input : Section16CompositionInput)
    (geom : Section16Geometry input) : Fintype (section16ComposedTreeBranch input geom) := by
  dsimp [section16ComposedTreeBranch]
  letI := geom.innerOmegaFintype
  infer_instance

/-- `0 < outLabelMultiplicity`: the Def-7.5(2) constant fiber card is positive,
supplied directly by the outer reader's `outLabelMultiplicity_pos` non-degeneracy
field (every reader label is carried by at least one outgoing edge, so the
label-fiber branch `Ω_{ξ_out}` is nonempty). -/
theorem section16ComposedOutLabelMultiplicity_pos (input : Section16CompositionInput)
    (geom : Section16Geometry input) : 0 < geom.outLabelMultiplicity :=
  input.outerTree.outLabelMultiplicity_pos

/-- The label-fiber branch is nonempty (`outLabelMultiplicity > 0` by
`section16ComposedOutLabelMultiplicity_pos`, and `Ω_in` is nonempty). -/
instance section16ComposedTreeBranch_nonempty (input : Section16CompositionInput)
    (geom : Section16Geometry input) : Nonempty (section16ComposedTreeBranch input geom) := by
  dsimp [section16ComposedTreeBranch]
  let := geom.innerOmegaNonempty
  -- `outLabelMultiplicity` is positive by the outer reader's non-degeneracy field
  -- `outLabelMultiplicity_pos` (`section16ComposedOutLabelMultiplicity_pos`).
  have hpos : 0 < geom.outLabelMultiplicity :=
    section16ComposedOutLabelMultiplicity_pos input geom
  exact ⟨⟨⟨0, hpos⟩, Classical.arbitrary _⟩⟩

/-- The per-`ξ_out` label fiber of outgoing edges (the Def-7.5(2) fiber of `ξ_out`):
the subtype of outgoing edges of `a_out` whose reader label is `ξ_out`. -/
abbrev section16ComposedOutLabelFiber (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (ξ_out : input.outerTree.Omega) : Type :=
  {e_out : {e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge //
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out = a_out} //
    geom.readerOmega (geom.outerTuple tupleD)
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out.1) = ξ_out}

/-- The per-`ξ_out` fiber bijection `Fin outLabelMultiplicity ≃ Ω_{ξ_out}` (paper
step 8 regular form): from the Def-7.5(2) constant fiber card `outLabelFiber_card`,
the label fiber of `ξ_out` has exactly `outLabelMultiplicity` outgoing edges, so it
is in canonical bijection with `Fin outLabelMultiplicity` (`Fintype.equivFinOfCardEq`). -/
noncomputable def section16ComposedFiberBij (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (ξ_out : input.outerTree.Omega) :
    Fin geom.outLabelMultiplicity ≃
      section16ComposedOutLabelFiber input geom tupleD a_out ξ_out := by
  classical
  exact (Fintype.equivFinOfCardEq
    (geom.outLabelFiber_card (geom.outerTuple tupleD) a_out ξ_out)).symm

/-- Recover the outgoing index `i_out : Fin degLeft` from a fiber-index at outer leaf
label `ξ_out`: the index of the edge `section16ComposedFiberBij ξ_out fiberIdx`.  This
is the NODE-DETERMINED outgoing index — it depends only on the parent leaf label
`ξ_out` and the fiber-index, not on the full graph label. -/
noncomputable def section16ComposedFiberToIndex (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (ξ_out : input.outerTree.Omega)
    (fiberIdx : Fin geom.outLabelMultiplicity) :
    Fin input.numeric.outer.params.degLeft :=
  section16OuterEdgeIndex input geom tupleD
    ((section16ComposedFiberBij input geom tupleD a_out ξ_out fiberIdx).1).1

/-- The forward fiber-index of an outgoing index `i_out`: the position of `i_out`
within the label fiber of its own label `ξ_out = readerOmega(label(outEdges i_out))`.
This is the inverse of `section16ComposedFiberToIndex` restricted to `i_out`'s label. -/
noncomputable def section16ComposedIndexToFiber (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (i_out : Fin input.numeric.outer.params.degLeft) :
    Fin geom.outLabelMultiplicity :=
  (section16ComposedFiberBij input geom tupleD a_out
    (geom.readerOmega (geom.outerTuple tupleD)
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
        ((geom.outEdges (geom.outerTuple tupleD) a_out) i_out).1))).symm
    ⟨((geom.outEdges (geom.outerTuple tupleD) a_out) i_out), rfl⟩

/-- The extended-tree leaf assigned to a composed label `⟨i, ξ_in⟩` (paper step 8): the leaf of
`T_{a_out}` chosen by the `i`-th outgoing outer edge, extended by the LABEL-FIBER branch
`⟨fiberIdx(i), ξ_in⟩`, where `fiberIdx(i)` is the position of `i` within the label fiber `Ω_{ξ_out}`
of its own outer label `ξ_out = label(outEdges i)`.  Branching the final level over the regular
label fiber `Fin outLabelMultiplicity × Ω_in` records the fiber-index (WHICH same-label edge) and
the inner label `ξ_in`, so the recovered outgoing index is NODE-DETERMINED (its label
IS the parent outer leaf `ξ_out`). -/
noncomputable def section16ComposedOmegaToLeaf (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (ξ : section16ComposedReaderOmega input geom) :
    ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Leaf :=
  (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendLeafInOmega
    (section16ComposedTreeBranch input geom)
    (section16OuterLeafAtIndex input geom tupleD a.1 ξ.1)
    ⟨section16ComposedIndexToFiber input geom tupleD a.1 ξ.1, ξ.2⟩

/-- Helper: `outEdges (outerEdgeIndex e) = e` for an outgoing edge `e` of `a_out`
(the `outEdges`/`outerEdgeIndex` round-trip on the image of `outEdges`). -/
theorem section16ComposedFiberToIndex_recovers_edge (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (e : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge)
    (hle : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e = a_out) :
    ((geom.outEdges (geom.outerTuple tupleD) a_out)
        (section16OuterEdgeIndex input geom tupleD e)).1 = e := by
  unfold section16OuterEdgeIndex
  rw [show (geom.outEdges (geom.outerTuple tupleD)
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e)).symm
        ⟨e, rfl⟩ =
        (geom.outEdges (geom.outerTuple tupleD) a_out).symm ⟨e, hle⟩ by
    cases hle
    rfl]
  rw [Equiv.apply_symm_apply]

/-- **Fiber round-trip on the outgoing edge.**  `section16ComposedFiberToIndex` at the
label `ξ_out` and the fiber-index `section16ComposedIndexToFiber i_orig` recovers an
outgoing index whose edge is exactly `outEdges i_orig`, PROVIDED the keying label
`ξ_out` is the label of `i_orig`'s own outgoing edge.  Proof: both the forward
`section16ComposedIndexToFiber` and the backward `section16ComposedFiberToIndex` use
the SAME per-`ξ_out` bijection `section16ComposedFiberBij`, so its `apply_symm_apply`
round-trip returns the original fiber element `⟨outEdges i_orig, …⟩`, and
`section16OuterEdgeIndex` inverts `outEdges`. -/
theorem section16ComposedFiberToIndex_indexToFiber_edge (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (i_orig : Fin input.numeric.outer.params.degLeft) :
    ((geom.outEdges (geom.outerTuple tupleD) a_out)
        (section16ComposedFiberToIndex input geom tupleD a_out
          (geom.readerOmega (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
              ((geom.outEdges (geom.outerTuple tupleD) a_out) i_orig).1))
          (section16ComposedIndexToFiber input geom tupleD a_out i_orig))).1
      = ((geom.outEdges (geom.outerTuple tupleD) a_out) i_orig).1 := by
  classical
  -- The keying label `ξ_out` is definitionally `readerOmega (label (outEdges i_orig))`, the
  -- exact label by which `section16ComposedIndexToFiber i_orig` keys its bijection.  So
  -- `fiberBij ξ_out (indexToFiber i_orig) = fiberBij ξ_out ((fiberBij ξ_out).symm ⟨outEdges
  -- i_orig, …⟩) = ⟨outEdges i_orig, …⟩` by `apply_symm_apply`, up to defeq.
  -- `section16ComposedFiberToIndex ξ_out f = outerEdgeIndex (fiberBij ξ_out f).1`.
  show ((geom.outEdges (geom.outerTuple tupleD) a_out)
      (section16OuterEdgeIndex input geom tupleD
        ((section16ComposedFiberBij input geom tupleD a_out
          (geom.readerOmega (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
              ((geom.outEdges (geom.outerTuple tupleD) a_out) i_orig).1))
          (section16ComposedIndexToFiber input geom tupleD a_out i_orig)).1).1)).1
    = ((geom.outEdges (geom.outerTuple tupleD) a_out) i_orig).1
  -- The round-trip: the fiber element selected is exactly `⟨outEdges i_orig, rfl⟩`.
  have hroundtrip :
      section16ComposedFiberBij input geom tupleD a_out
          (geom.readerOmega (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
              ((geom.outEdges (geom.outerTuple tupleD) a_out) i_orig).1))
          (section16ComposedIndexToFiber input geom tupleD a_out i_orig)
        = ⟨(geom.outEdges (geom.outerTuple tupleD) a_out) i_orig, rfl⟩ :=
    (section16ComposedFiberBij input geom tupleD a_out _).apply_symm_apply _
  rw [hroundtrip]
  -- Now `e := (outEdges i_orig).1` leaves `a_out`; `outEdges (outerEdgeIndex e) = e`.
  exact section16ComposedFiberToIndex_recovers_edge input geom tupleD a_out
    ((geom.outEdges (geom.outerTuple tupleD) a_out) i_orig).1
    ((geom.outEdges (geom.outerTuple tupleD) a_out) i_orig).2

/-- **Fiber round-trip on the INDEX.**  Strengthening of
`section16ComposedFiberToIndex_indexToFiber_edge`: the recovered outgoing index EQUALS
`i_orig` (not merely shares its edge), because the outgoing-edge enumeration
`outEdges` is an `Equiv` (hence injective).  This is the form needed for the §16
backward direction: `section16ComposedPathEval` and `section16ComposedFinalEval` read
`section16RestrictSigmaA σ i_out` keyed by the literal `Fin degLeft` index, so the
recovered index must be `i_orig` ON THE NOSE, which the index round-trip provides. -/
theorem section16ComposedFiberToIndex_indexToFiber_eq (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (i_orig : Fin input.numeric.outer.params.degLeft) :
    section16ComposedFiberToIndex input geom tupleD a_out
        (geom.readerOmega (geom.outerTuple tupleD)
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
            ((geom.outEdges (geom.outerTuple tupleD) a_out) i_orig).1))
        (section16ComposedIndexToFiber input geom tupleD a_out i_orig)
      = i_orig := by
  classical
  -- The edge round-trip gives `(outEdges i_out).1 = (outEdges i_orig).1`; the subtype
  -- `{e // left e = a}` is determined by `.1`, so `outEdges i_out = outEdges i_orig`, and
  -- `outEdges` injective (it is an `Equiv`) gives the index equality.
  apply (geom.outEdges (geom.outerTuple tupleD) a_out).injective
  apply Subtype.ext
  exact section16ComposedFiberToIndex_indexToFiber_edge input geom tupleD a_out i_orig

/-- **Fiber-to-index lands in the keying label's fiber.**  The outgoing index
`section16ComposedFiberToIndex ξ_out fiberIdx` has reader label exactly `ξ_out`: it is
the index of the fiber edge `(fiberBij ξ_out fiberIdx).1`, which carries label `ξ_out`
by construction (`.2` of the fiber subtype).  This is the node-determinacy core: the
recovered outgoing index's label is the parent leaf label `ξ_out`. -/
theorem section16ComposedFiberToIndex_label (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (ξ_out : input.outerTree.Omega) (fiberIdx : Fin geom.outLabelMultiplicity) :
    geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
          ((geom.outEdges (geom.outerTuple tupleD) a_out)
            (section16ComposedFiberToIndex input geom tupleD a_out ξ_out fiberIdx)).1)
      = ξ_out := by
  classical
  unfold section16ComposedFiberToIndex
  -- The fiber edge `e := (fiberBij ξ_out fiberIdx).1` leaves `a_out` (`.1.2`) and carries
  -- label `ξ_out` (`.2`).  `outEdges (outerEdgeIndex e) = e` recovers it.
  rw [section16ComposedFiberToIndex_recovers_edge input geom tupleD a_out
    ((section16ComposedFiberBij input geom tupleD a_out ξ_out fiberIdx).1).1
    ((section16ComposedFiberBij input geom tupleD a_out ξ_out fiberIdx).1).2]
  exact (section16ComposedFiberBij input geom tupleD a_out ξ_out fiberIdx).2

/-- **`section16ComposedIndexToFiber` separates indices with the same outer leaf.**
If two outgoing indices `i₁, i₂` give the SAME outer leaf (`outerLeafAtIndex`) and the
SAME fiber-index (`indexToFiber`), they are equal.  Proof: the outer leaf agreement,
through the outer `omegaToLeaf_injective`, forces the SAME outer label `ξ_out`; the
fiber bijection `section16ComposedFiberBij ξ_out` is then injective on `⟨outEdges i, …⟩`,
so the edges agree, and `outEdges` injective (an `Equiv`) gives `i₁ = i₂`. -/
theorem section16ComposedIndexToFiber_outerLeaf_inj (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (i₁ i₂ : Fin input.numeric.outer.params.degLeft)
    (hleaf : section16OuterLeafAtIndex input geom tupleD a_out i₁
      = section16OuterLeafAtIndex input geom tupleD a_out i₂)
    (hfib : section16ComposedIndexToFiber input geom tupleD a_out i₁
      = section16ComposedIndexToFiber input geom tupleD a_out i₂) :
    i₁ = i₂ := by
  classical
  -- The two outer labels coincide (outer `omegaToLeaf` injective on `outerLeafAtIndex`).
  have hξ : geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
          ((geom.outEdges (geom.outerTuple tupleD) a_out) i₁).1)
      = geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
          ((geom.outEdges (geom.outerTuple tupleD) a_out) i₂).1) := by
    have := hleaf
    unfold section16OuterLeafAtIndex at this
    exact input.outerTree.omegaToLeaf_injective (geom.outerTuple tupleD) a_out this
  -- `outEdges i = (fiberBij ξ_out_i (indexToFiber i)).1.1` (the fiber round-trip).
  apply (geom.outEdges (geom.outerTuple tupleD) a_out).injective
  apply Subtype.ext
  have hround₁ : ((section16ComposedFiberBij input geom tupleD a_out
        (geom.readerOmega (geom.outerTuple tupleD)
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
            ((geom.outEdges (geom.outerTuple tupleD) a_out) i₁).1))
        (section16ComposedIndexToFiber input geom tupleD a_out i₁)).1).1
      = ((geom.outEdges (geom.outerTuple tupleD) a_out) i₁).1 :=
    congrArg (fun e => (e.1).1)
      ((section16ComposedFiberBij input geom tupleD a_out _).apply_symm_apply
        ⟨(geom.outEdges (geom.outerTuple tupleD) a_out) i₁, rfl⟩)
  have hround₂ : ((section16ComposedFiberBij input geom tupleD a_out
        (geom.readerOmega (geom.outerTuple tupleD)
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
            ((geom.outEdges (geom.outerTuple tupleD) a_out) i₂).1))
        (section16ComposedIndexToFiber input geom tupleD a_out i₂)).1).1
      = ((geom.outEdges (geom.outerTuple tupleD) a_out) i₂).1 :=
    congrArg (fun e => (e.1).1)
      ((section16ComposedFiberBij input geom tupleD a_out _).apply_symm_apply
        ⟨(geom.outEdges (geom.outerTuple tupleD) a_out) i₂, rfl⟩)
  -- The two `fiberBij`-applied fiber elements agree (same keying label `hξ`, same
  -- fiber-index `hfib`), so their `.1.1` edges agree.
  rw [← hround₁, ← hround₂]
  clear hround₁ hround₂ hleaf
  rw [hξ, hfib]

/-- **Composed `omegaToLeaf` injectivity (paper Def 7.5(1): leaves ARE the labels).**
The composed reader's `omegaToLeaf` is injective: `restrictLeafInOmega` recovers the
inner label `ξ_in` and the fiber-index exactly, and the outer prefix `outerLeafAtIndex
i`; the outer `omegaToLeaf_injective` + the fiber bijection
(`section16ComposedIndexToFiber_outerLeaf_inj`) then force the outgoing index `i` to
agree.  So distinct composed labels give distinct leaves: the §16 composed reader is a
Def-7.5(1) tree reader, and can serve as the outer tree of a further composition. -/
theorem section16ComposedOmegaToLeaf_injective (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA) :
    Function.Injective (section16ComposedOmegaToLeaf input geom tupleD a) := by
  classical
  intro ξ₁ ξ₂ heq
  -- Apply `restrictLeafInOmega` to recover the outer prefix (fst) and final branch (snd).
  have hrestrict := congrArg ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega
    (section16ComposedTreeBranch input geom)) heq
  unfold section16ComposedOmegaToLeaf at hrestrict
  have hleaf := congrArg Prod.fst hrestrict
  have hfin := congrArg Prod.snd hrestrict
  simp only
    [(input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega_extendLeafInOmega_fst
      (section16ComposedTreeBranch input geom),
     (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega_extendLeafInOmega_snd
      (section16ComposedTreeBranch input geom)] at hleaf hfin
  obtain ⟨hfib, hxi⟩ := Prod.ext_iff.mp hfin
  -- The outgoing index `ξ₁.1 = ξ₂.1` (outer leaf + fiber-index agreement).
  have hi : ξ₁.1 = ξ₂.1 :=
    section16ComposedIndexToFiber_outerLeaf_inj input geom tupleD a.1 ξ₁.1 ξ₂.1 hleaf hfib
  exact Prod.ext hi hxi

/-! ### Def-7.5 tree-reader data of the composed RM-RR (paper step 8)

The composed satisfiability tree is the outer tree `T_{a_out}` extended by one
final level branched over the label fiber `Fin outLabelMultiplicity × Ω_in`
(`section16ComposedTreeBranch`), whose final-level values are the inner evaluations
`section16ComposedFinalEval`.  We assemble the `RMRRTreeReaderData` for the composed RM-RR
from this `extendOneLevelInOmega` tree, the §16 composed eval/proj data, and the
sat-extraction lemmas above. -/

/-- The composed reader's label set `Ω = [degleft_out] × Ω_in` is identified with
the composed graph's own `Omega` field by `rfl`; the `readerOmega` map is the
identity. -/
def section16ComposedReaderLabel (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (ξ : (section16ComposedReader input geom tupleD).evalGraph.graph.Omega) :
    section16ComposedReaderOmega input geom :=
  ξ

/-- The inner RM-RPR label-fiber count: the number of inner edges leaving a fixed
inner left vertex carrying a fixed inner label.  This is the inner factor
of the composed reader's label multiplicity (the outer factor is `1`, since the
composed outgoing index pins the outer edge exactly).  It is the
`labelFiberMultiplicity` carried by the inner RM-RPR algorithm (the §8.6
`enum_roundtrip` singleton, scaled by `T(Δ)` in §8.5(5)), not `degLeft`, which
over-counts. -/
def section16InnerLabelMultiplicity (input : Section16CompositionInput)
    (_geom : Section16Geometry input) : ℕ :=
  input.numeric.inner.labelFiberMultiplicity

/-- The inner per-`(left, label)` fiber count of the inner RM-RPR instance selected
by the outer edge `e_out`: the number of inner edges `e_in` whose (uniform) left
vertex is `a_in` and whose (uniform) label is `ξ_in`.  This is the inner
factor of the composed label multiplicity (the outer factor is `1`, by
`section16_outerEdgeIndexFiber_card`).  Its independence of the tuple and edge is the §13
expander regularity (`section16InnerLabelFiberCard_eq`); this definition isolates the
quantity so the composed fiber card reduces to it (`section16_composedLabelFiber_card`). -/
noncomputable def section16InnerLabelFiberCard (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge)
    (a_in : geom.innerA) (ξ_in : geom.innerOmega) : ℕ := by
  classical
  letI := (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
  exact Fintype.card
    {e_in : (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge //
      geom.innerAEquiv (section16QueriedPoints input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in) = a_in ∧
        geom.innerLabelEquiv (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in) = ξ_in}

/-- The composed graph's edge type is finite (instance form), so subtype label
fibers have well-defined cardinalities. -/
noncomputable instance section16ComposedEdge_fintype (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point) :
    Fintype (section16ComposedEdge input geom tupleD) :=
  (section16ComposedGraph input geom tupleD).fintypeEdge

open Classical in
/-- **Composed label-fiber split** (paper step 4–6): the composed per-`(a, ξ)`
label fiber of the composed graph equals the inner per-`(a_in, ξ_in)` fiber of the
inner RM-RPR instance over the UNIQUE outer edge leaving `a_out` with outgoing
index `ξ.1`.  The outer factor collapses to `1` (`section16_outerEdgeIndexFiber_card`),
so the composed count is `1 · (inner fiber card)`.  The composed reader's
`outLabelFiber_card` combines this with the tuple-independence of the inner fiber card
(§13 expander regularity, `section16InnerLabelFiberCard_eq`). -/
theorem section16_composedLabelFiber_card (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (section16ComposedGraph input geom tupleD).A)
    (ξ : Fin input.numeric.outer.params.degLeft × geom.innerOmega) :
    Fintype.card
      {e : {e : section16ComposedEdge input geom tupleD //
          (section16ComposedGraph input geom tupleD).left e = a} //
        (section16ComposedGraph input geom tupleD).label e.1 = ξ}
      = section16InnerLabelFiberCard input geom tupleD
          ((geom.outEdges (geom.outerTuple tupleD) a.1) ξ.1).1 a.2 ξ.2 := by
  classical
  let : ∀ e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge,
      Fintype (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge :=
    fun e_out => (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.fintypeEdge
  -- Rewrite the composed `left = a ∧ label = ξ` conditions into the product form
  -- `(outerLeft = a.1 ∧ outerEdgeIndex = ξ.1) ∧ (innerLeft = a.2 ∧ innerLabel = ξ.2)`.
  have hsplit :
      Fintype.card
        {e : {e : section16ComposedEdge input geom tupleD //
            (section16ComposedGraph input geom tupleD).left e = a} //
          (section16ComposedGraph input geom tupleD).label e.1 = ξ}
        = Fintype.card {e : section16ComposedEdge input geom tupleD //
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e.1 = a.1 ∧
              section16OuterEdgeIndex input geom tupleD e.1 = ξ.1) ∧
            (geom.innerAEquiv (section16QueriedPoints input geom tupleD
                  ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
                  ((section16InnerInstance input geom tupleD e.1).evalGraph.base.graph.left e.2)
                = a.2 ∧
              geom.innerLabelEquiv (section16QueriedPoints input geom tupleD
                  ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e.1))
                  ((section16InnerInstance input geom tupleD e.1).evalGraph.base.graph.label e.2)
                = ξ.2)} := by
    apply Fintype.card_congr
    -- Flatten the nested subtype `{e // left=a // label=ξ}` to `{e // left=a ∧ label=ξ}`,
    -- then re-express both equalities componentwise on the product carriers.
    refine (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun e : section16ComposedEdge input geom tupleD =>
          (section16ComposedGraph input geom tupleD).left e = a)
        (fun e => (section16ComposedGraph input geom tupleD).label e = ξ)).trans
      (Equiv.subtypeEquivRight ?_)
    intro e
    constructor
    · rintro ⟨hleft, hlabel⟩
      refine ⟨⟨congrArg Prod.fst hleft, congrArg Prod.fst hlabel⟩,
        congrArg Prod.snd hleft, congrArg Prod.snd hlabel⟩
    · rintro ⟨⟨hol, hoi⟩, hil, hila⟩
      exact ⟨Prod.ext hol hil, Prod.ext hoi hila⟩
  rw [hsplit]
  -- Apply the `Σ`-fiber split: outer factor (singleton) × inner per-label fiber.
  refine (card_sigmaSubtype_and
    (α := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge)
    (β := fun e_out => (section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.Edge)
    (p := fun e_out =>
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out = a.1 ∧
        section16OuterEdgeIndex input geom tupleD e_out = ξ.1)
    (q := fun e_out e_in =>
      geom.innerAEquiv (section16QueriedPoints input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
          ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.left e_in) = a.2 ∧
        geom.innerLabelEquiv (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out))
            ((section16InnerInstance input geom tupleD e_out).evalGraph.base.graph.label e_in)
          = ξ.2)).trans ?_
  -- The outer filter is the singleton `{e₀}` where `e₀ = (outEdges a.1 ξ.1).1`.
  have he0_left :
      (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left
          ((geom.outEdges (geom.outerTuple tupleD) a.1) ξ.1).1 = a.1 :=
    ((geom.outEdges (geom.outerTuple tupleD) a.1) ξ.1).2
  have hfilter :
      (Finset.univ.filter (fun e_out =>
        (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out = a.1 ∧
          section16OuterEdgeIndex input geom tupleD e_out = ξ.1))
        = {((geom.outEdges (geom.outerTuple tupleD) a.1) ξ.1).1} := by
    apply Finset.ext
    intro e_out
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hleft, hidx⟩
      -- `outEdges (left e_out) (outerEdgeIndex e_out) = ⟨e_out, rfl⟩`; with `idx = ξ.1`
      -- and `left = a.1` this gives `e_out = (outEdges a.1 ξ.1).1`.
      have hround :
          (geom.outEdges (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out))
              (section16OuterEdgeIndex input geom tupleD e_out) = ⟨e_out, rfl⟩ := by
        unfold section16OuterEdgeIndex
        exact Equiv.apply_symm_apply _ _
      rw [hidx] at hround
      have hval : ((geom.outEdges (geom.outerTuple tupleD)
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out))
            ξ.1).1 = e_out := congrArg Subtype.val hround
      rw [← hleft]
      exact hval.symm
    · rintro rfl
      exact ⟨he0_left, section16_outerEdgeIndex_outEdges input geom tupleD a.1 ξ.1⟩
  rw [hfilter, Finset.sum_singleton]
  rfl

/-- **Inner per-label fiber-card regularity** (paper step 5, the §13 expander
combinatorics): the inner per-`(a_in, ξ_in)` label fiber of the
inner RM-RPR instance has the tuple/edge-independent cardinality
`section16InnerLabelMultiplicity` (= the inner algorithm's `labelFiberMultiplicity`,
the §8.6 `enum_roundtrip` singleton scaled by `T(Δ)` in §8.5(5)).  The abstract
left/label equivalences transport the concrete fiber `output_labelFiberCard_regular`
of the inner RM-RPR onto the uniform `(a_in, ξ_in)` indexing. -/
theorem section16InnerLabelFiberCard_eq (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge)
    (a_in : geom.innerA) (ξ_in : geom.innerOmega) :
    section16InnerLabelFiberCard input geom tupleD e_out a_in ξ_in
      = section16InnerLabelMultiplicity input geom := by
  classical
  set tuple := section16QueriedPoints input geom tupleD
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out)
    with htuple
  let := (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.fintypeEdge
  -- Transport the abstract `(innerAEquiv, innerLabelEquiv)` fiber onto the concrete
  -- `(left = aEquiv.symm a_in ∧ label = labelEquiv.symm ξ_in)` fiber.
  have hequiv :
      {e_in : (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.Edge //
          geom.innerAEquiv tuple
              ((input.numeric.inner.instanceOf tuple).evalGraph.base.graph.left e_in) = a_in ∧
            geom.innerLabelEquiv tuple
              ((input.numeric.inner.instanceOf tuple).evalGraph.base.graph.label e_in) = ξ_in} ≃
        {e_in : (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.Edge //
          (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.left e_in
              = (geom.innerAEquiv tuple).symm a_in ∧
            (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.label e_in
              = (geom.innerLabelEquiv tuple).symm ξ_in} := by
    refine Equiv.subtypeEquivRight ?_
    intro e_in
    constructor
    · rintro ⟨hA, hL⟩
      exact ⟨(geom.innerAEquiv tuple).eq_symm_apply.2 hA,
        (geom.innerLabelEquiv tuple).eq_symm_apply.2 hL⟩
    · rintro ⟨hA, hL⟩
      exact ⟨(geom.innerAEquiv tuple).eq_symm_apply.1 hA,
        (geom.innerLabelEquiv tuple).eq_symm_apply.1 hL⟩
  have hfield := input.numeric.inner.output_labelFiberCard_regular tuple
    ((geom.innerAEquiv tuple).symm a_in) ((geom.innerLabelEquiv tuple).symm ξ_in)
  calc section16InnerLabelFiberCard input geom tupleD e_out a_in ξ_in
      = Fintype.card
          {e_in : (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.Edge //
            (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.left e_in
                = (geom.innerAEquiv tuple).symm a_in ∧
              (input.numeric.inner.instanceOf tuple).evalGraph.base.graph.label e_in
                = (geom.innerLabelEquiv tuple).symm ξ_in} := by
        rw [section16InnerLabelFiberCard]; exact Fintype.card_congr hequiv
    _ = section16InnerLabelMultiplicity input geom := by
        rw [section16InnerLabelMultiplicity, ← hfield]
        convert rfl using 2


/-- The composed reader's leaf projection (Def 7.5(3)): the inner projection of the
restricted left label at the inner label component, indexed by the outgoing slot.
The composed graph `proj` is exactly this; see `proj_eq_leaf`. -/
noncomputable def section16ComposedLeafProj (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (section16ComposedReader input geom tupleD).evalGraph.graph.A)
    (sigmaA : (section16ComposedSigmaA input geom).Decoded)
    (ξ : (section16ComposedReader input geom tupleD).evalGraph.graph.Omega) :
    input.numeric.inner.targetDomain.Decoded :=
  geom.innerProj a.2
    (section16RestrictSigmaA input geom sigmaA ξ.1) ξ.2

/-- The value-carrier bridge `outer.targetDomain.Value ≃ inner.targetDomain.Value`
of the composed reader (paper: all RM value carriers are `𝔽`).  The composed
path/leaf evaluations live over `outer.targetDomain.Value`; the composed reader's
`leafEvalOf` table lives over `inner.targetDomain.Value`.  This is the derivable
composite `outer.targetDomain.Value -(valueEquiv)→ outer.sourceDomain.Value
-(targetValueEquiv.symm)→ inner.targetDomain.Value`. -/
def section16ComposedValueBridge (input : Section16CompositionInput)
    (geom : Section16Geometry input) :
    input.numeric.outer.targetDomain.Value ≃ input.numeric.inner.targetDomain.Value :=
  input.outerTree.valueEquiv.trans geom.targetValueEquiv.symm

/-- Recover an outgoing-edge index `i_out` from an outer-tree leaf `ξ_out`:
the (classically chosen) index whose `section16OuterLeafAtIndex` is `ξ_out`, with a
default fallback when the leaf is not in the image of any outgoing slot.  On the
image of `omegaToLeaf` (the only leaves the composed reader queries) this returns a
witnessing index, so the recorded path/leaf value is the composed eval. -/
noncomputable def section16RecoverOuterIndex (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (leaf : (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).Leaf) :
    Fin input.numeric.outer.params.degLeft := by
  classical
  exact
    if h : ∃ i, section16OuterLeafAtIndex input geom tupleD a_out i = leaf then
      h.choose
    else
      Classical.arbitrary (Fin input.numeric.outer.params.degLeft)

/-- **Def 7.5(2) Labeling, image form.**  Every outer satisfiability-tree leaf is
`section16OuterLeafAtIndex a_out i` for some outgoing-edge index `i`.  Proof:
`omegaToLeaf` is onto (`geom.outerOmegaToLeaf_surjective`), so `leaf = omegaToLeaf
ξ_out`; the Def-7.5(2) label-fiber has the constant nonzero multiplicity, so some
outgoing edge `e` of `a_out` carries `ξ_out = readerOmega(label e)`; its index `i :=
section16OuterEdgeIndex e` then has `section16OuterLeafAtIndex a_out i = omegaToLeaf
(readerOmega(label e)) = leaf`.  (The fiber is nonempty because the supplied index
`i₀` exhibits at least one outgoing edge of `a_out`, forcing the constant
`outLabelMultiplicity` to be positive.) -/
theorem section16OuterLeafAtIndex_surjective (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (i₀ : Fin input.numeric.outer.params.degLeft)
    (leaf : (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).Leaf) :
    ∃ i, section16OuterLeafAtIndex input geom tupleD a_out i = leaf := by
  classical
  -- `leaf` is `omegaToLeaf ξ_out` for some reader label `ξ_out` (Def 7.5(1)/(2) onto).
  obtain ⟨ξ_out, hξ⟩ :=
    geom.outerOmegaToLeaf_surjective (geom.outerTuple tupleD) a_out leaf
  -- The Def-7.5(2) label fiber of `ξ_out` is nonempty: its card equals the constant
  -- `outLabelMultiplicity`, which is positive because `i₀` exhibits an outgoing edge.
  have hpos : 0 < geom.outLabelMultiplicity := by
    -- The fiber over the label of the `i₀`-th outgoing edge is nonempty.
    set e₀ := ((geom.outEdges (geom.outerTuple tupleD) a_out) i₀).1 with he₀
    set ξ₀ := geom.readerOmega (geom.outerTuple tupleD)
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e₀) with hξ₀
    have hmem :
        Nonempty
          {e_out : {e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge //
              (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out = a_out} //
            geom.readerOmega (geom.outerTuple tupleD)
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out.1) = ξ₀} :=
      ⟨⟨(geom.outEdges (geom.outerTuple tupleD) a_out) i₀, rfl⟩⟩
    have hcard := geom.outLabelFiber_card (geom.outerTuple tupleD) a_out ξ₀
    rw [← hcard]
    exact Fintype.card_pos_iff.mpr hmem
  -- Hence some outgoing edge of `a_out` carries `ξ_out`.
  have hfib :
      Nonempty
        {e_out : {e_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.Edge //
            (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e_out = a_out} //
          geom.readerOmega (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label e_out.1) = ξ_out} := by
    rw [← Fintype.card_pos_iff, geom.outLabelFiber_card (geom.outerTuple tupleD) a_out ξ_out]
    exact hpos
  obtain ⟨⟨⟨e, hle⟩, hlabel⟩⟩ := hfib
  simp only at hlabel
  -- Its index `i := section16OuterEdgeIndex e` satisfies `section16OuterLeafAtIndex i = leaf`.
  refine ⟨section16OuterEdgeIndex input geom tupleD e, ?_⟩
  -- `outEdges (outerEdgeIndex e) = e` because `e` leaves `a_out`.
  have hround :
      ((geom.outEdges (geom.outerTuple tupleD) a_out)
          (section16OuterEdgeIndex input geom tupleD e)).1 = e := by
    unfold section16OuterEdgeIndex
    rw [show (geom.outEdges (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.left e)).symm ⟨e, rfl⟩ =
          (geom.outEdges (geom.outerTuple tupleD) a_out).symm ⟨e, hle⟩ by
      cases hle
      rfl]
    rw [Equiv.apply_symm_apply]
  show geom.omegaToLeaf (geom.outerTuple tupleD) a_out
      (geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
          ((geom.outEdges (geom.outerTuple tupleD) a_out)
            (section16OuterEdgeIndex input geom tupleD e)).1)) = leaf
  rw [hround, hlabel]
  exact hξ

/-- **`section16RecoverOuterIndex` spec.**  Given an outgoing index `i₀` exhibiting
that `a_out` has outgoing edges (so every leaf is an outgoing-slot label leaf,
`section16OuterLeafAtIndex_surjective`), the recovered index `section16RecoverOuterIndex
a_out leaf` satisfies `section16OuterLeafAtIndex a_out (recover leaf) = leaf` for EVERY
outer leaf `leaf`.  This is the section identity that makes the
PREFIX leaf-eval depend only on the outer prefix (not on the final branch). -/
theorem section16RecoverOuterIndex_spec (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (i₀ : Fin input.numeric.outer.params.degLeft)
    (leaf : (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).Leaf) :
    section16OuterLeafAtIndex input geom tupleD a_out
        (section16RecoverOuterIndex input geom tupleD a_out leaf) = leaf := by
  classical
  have hex : ∃ i, section16OuterLeafAtIndex input geom tupleD a_out i = leaf :=
    section16OuterLeafAtIndex_surjective input geom tupleD a_out i₀ leaf
  unfold section16RecoverOuterIndex
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- **`section16RecoverOuterIndex` preserves the outer label.**  Recovering an
outgoing index from the leaf `section16OuterLeafAtIndex a_out i_orig` yields an index
whose reader label is the SAME as `i_orig`'s: `outerLeafAtIndex j = omegaToLeaf
(readerOmega(label(outEdges j)))`, so `outerLeafAtIndex (recover (outerLeafAtIndex
i_orig)) = outerLeafAtIndex i_orig` (by `recover_spec`), and the outer
`omegaToLeaf_injective` strips `omegaToLeaf` to equate the two reader labels.  This is
the §16 label-fiber identity making the recovered outgoing index NODE-DETERMINED — its
keying label is `i_orig`'s own label, so `section16ComposedFiberToIndex_indexToFiber_edge`
reproduces the original edge. -/
theorem section16RecoverOuterIndex_label_eq (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (i_orig : Fin input.numeric.outer.params.degLeft) :
    geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
          ((geom.outEdges (geom.outerTuple tupleD) a_out)
            (section16RecoverOuterIndex input geom tupleD a_out
              (section16OuterLeafAtIndex input geom tupleD a_out i_orig))).1)
      = geom.readerOmega (geom.outerTuple tupleD)
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
          ((geom.outEdges (geom.outerTuple tupleD) a_out) i_orig).1) := by
  classical
  -- `recover_spec`:
  -- `outerLeafAtIndex (recover (outerLeafAtIndex i_orig)) = outerLeafAtIndex i_orig`.
  have hrec := section16RecoverOuterIndex_spec input geom tupleD a_out i_orig
    (section16OuterLeafAtIndex input geom tupleD a_out i_orig)
  -- `outerLeafAtIndex j = omegaToLeaf (readerOmega (label (outEdges j)))`.
  unfold section16OuterLeafAtIndex at hrec
  exact input.outerTree.omegaToLeaf_injective (geom.outerTuple tupleD) a_out hrec

/-- **Node-determinacy of the recovered outgoing index.**  The index recovered by
`section16ComposedLeafEvalOf` — `section16ComposedFiberToIndex (label(outEdges(recover
outerLeaf))) fiberIdx` — has `outerLeafAtIndex` equal to the outer prefix `outerLeaf`,
for EVERY fiber-index `fiberIdx`.  Proof: the recovered index's label is `ξ_out :=
label(outEdges(recover outerLeaf))` (`section16ComposedFiberToIndex_label`), so its
`outerLeafAtIndex = omegaToLeaf ξ_out`; and `outerLeafAtIndex (recover outerLeaf) =
omegaToLeaf ξ_out = outerLeaf` (by `recover_spec`).  This is the heart of the §16
label-fiber forward direction: the recovered outgoing index lands on the SAME outer
leaf as the prefix, so its path-eval is pinned by the depth-`h` outer node. -/
theorem section16ComposedRecoveredIndex_outerLeaf_eq (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (i₀ : Fin input.numeric.outer.params.degLeft)
    (outerLeaf : (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).Leaf)
    (fiberIdx : Fin geom.outLabelMultiplicity) :
    section16OuterLeafAtIndex input geom tupleD a_out
        (section16ComposedFiberToIndex input geom tupleD a_out
          (geom.readerOmega (geom.outerTuple tupleD)
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
              ((geom.outEdges (geom.outerTuple tupleD) a_out)
                (section16RecoverOuterIndex input geom tupleD a_out outerLeaf)).1))
          fiberIdx)
      = outerLeaf := by
  classical
  set ξ_out := geom.readerOmega (geom.outerTuple tupleD)
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
      ((geom.outEdges (geom.outerTuple tupleD) a_out)
        (section16RecoverOuterIndex input geom tupleD a_out outerLeaf)).1) with hξ_out
  -- `outerLeafAtIndex (fiberToIndex ξ_out fiberIdx) = omegaToLeaf ξ_out` (fiber label law).
  have h1 : section16OuterLeafAtIndex input geom tupleD a_out
        (section16ComposedFiberToIndex input geom tupleD a_out ξ_out fiberIdx)
      = geom.omegaToLeaf (geom.outerTuple tupleD) a_out ξ_out := by
    show geom.omegaToLeaf (geom.outerTuple tupleD) a_out
        (geom.readerOmega (geom.outerTuple tupleD)
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
            ((geom.outEdges (geom.outerTuple tupleD) a_out)
              (section16ComposedFiberToIndex input geom tupleD a_out ξ_out fiberIdx)).1))
      = geom.omegaToLeaf (geom.outerTuple tupleD) a_out ξ_out
    rw [section16ComposedFiberToIndex_label input geom tupleD a_out ξ_out fiberIdx]
  -- `outerLeafAtIndex (recover outerLeaf) = omegaToLeaf ξ_out` and `= outerLeaf` (spec).
  have h2 : geom.omegaToLeaf (geom.outerTuple tupleD) a_out ξ_out = outerLeaf := by
    have hspec := section16RecoverOuterIndex_spec input geom tupleD a_out i₀ outerLeaf
    rw [section16OuterLeafAtIndex] at hspec
    rw [hξ_out]
    exact hspec
  rw [h1, h2]

/-- `0 < (section16InnerTreeShapeAt …).depth` — the inner satisfiability tree is
depth-1 (`RMRPRConstructionAlgorithm.depth_eq_one`), so its unique level exists. -/
theorem section16InnerTreeShapeAt_depth_pos (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (a : geom.innerA) :
    0 < (section16InnerTreeShapeAt input geom tupleD b_out a).depth := by
  rw [section16InnerTreeShapeAt,
    input.innerTree.treeShape_depth_eq, input.numeric.inner.depth_eq_one]
  exact Nat.one_pos

/-- The inner satisfiability tree is depth-1: its depth equals `1`. -/
theorem section16InnerTreeShapeAt_depth_eq_one (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (a : geom.innerA) :
    (section16InnerTreeShapeAt input geom tupleD b_out a).depth = 1 := by
  rw [section16InnerTreeShapeAt,
    input.innerTree.treeShape_depth_eq, input.numeric.inner.depth_eq_one]

/-- The inner satisfiability-tree leaf at `b_out` and concrete left vertex `a`
identified with the inner branch `ξ_in : Ω_in`.  Recovers the leaf of the inner
depth-1 tree carrying the inner label `ξ_in` (paper Def 7.5(1): the leaves of the
inner tree are the labels `Ω_in`).  Used to BRANCH the §16 composed tree's final
level by `ξ_in`. -/
noncomputable def section16ComposedInnerLeafAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (a : geom.innerA) (xi_in : geom.innerOmega) :
    (section16InnerTreeShapeAt input geom tupleD b_out a).Leaf :=
  input.innerTree.omegaToLeaf (section16QueriedPoints input geom tupleD b_out)
    ((geom.innerAEquiv (section16QueriedPoints input geom tupleD b_out)).symm a)
    ((geom.innerLabelEquiv (section16QueriedPoints input geom tupleD b_out)).symm xi_in)

/-- `section16ComposedInnerLeafAt` is onto the inner satisfiability-tree leaves: the
inner-tree leaf labelling `input.innerTree.omegaToLeaf` is surjective
(`omegaToLeaf_surjective`) and `innerLabelEquiv.symm` is an equivalence (onto), so
every inner leaf carries some inner branch `ξ_in`.  This is the carrier letting the
final `ξ_in`-branched composed level recover the inner-sat conjunct. -/
theorem section16ComposedInnerLeafAt_surjective (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (b_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.B)
    (a : geom.innerA) :
    Function.Surjective (section16ComposedInnerLeafAt input geom tupleD b_out a) := by
  intro leaf
  obtain ⟨ξ, hξ⟩ :=
    input.innerTree.omegaToLeaf_surjective (section16QueriedPoints input geom tupleD b_out)
      ((geom.innerAEquiv (section16QueriedPoints input geom tupleD b_out)).symm a) leaf
  refine ⟨geom.innerLabelEquiv (section16QueriedPoints input geom tupleD b_out) ξ, ?_⟩
  unfold section16ComposedInnerLeafAt
  rw [Equiv.symm_apply_apply]
  exact hξ

/-- The §16 composed final-level VALUE at outgoing index `i_out` and inner branch
`ξ_in`: the inner Def-7.5(1) value table `section16InnerLeafEvalAt` of the inner
RM-RPR `G_in^{b_out}` (with `b_out` selected by `i_out`), evaluated at the inner
leaf carrying `ξ_in` and the inner root level `⟨0, …⟩`.  This encodes the composed
tree's final `Ω_in`-branched level: "all final-`ξ_in`
leaves agree on the inner root value" is exactly inner-value tree-consistency
(`section16InnerSatAt_treeConsistent_iff`), hence the inner-sat conjunct of
`section16ComposedSat`.  Lives directly over `inner.targetDomain.Value` (no
`section16ComposedValueBridge`: the inner value carrier already is the composed
reader's target carrier). -/
noncomputable def section16ComposedFinalEval (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (sigmaA : (section16ComposedSigmaA input geom).Decoded)
    (i_out : Fin input.numeric.outer.params.degLeft)
    (xi_in : geom.innerOmega) :
    input.numeric.inner.targetDomain.Value :=
  let e_out := ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1
  let b_out := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
  section16InnerLeafEvalAt input geom tupleD b_out a.2
    (section16RestrictSigmaA input geom sigmaA i_out)
    (section16ComposedInnerLeafAt input geom tupleD b_out a.2 xi_in)
    ⟨0, section16InnerTreeShapeAt_depth_pos input geom tupleD b_out a.2⟩

/-- The composed reader's per-leaf codeword-evaluation table (Def 7.5(1)).
For an extended `Ω_in`-branched leaf `leaf` (recovering, via `restrictLeafInOmega`,
the FULL composed final branch `⟨i_out, ξ_in⟩ := (restrictLeafInOmega leaf).2`),
the depth-`h` entry is:
* `h < depth_out` (PREFIX): the composed path-eval `section16ComposedPathEval` at
  outgoing index `i_out := (restrictLeafInOmega leaf).2.1` and inner branch
  `ξ_in := (restrictLeafInOmega leaf).2.2`, transported to the composed reader's
  `inner.targetDomain.Value` carrier via the derivable `section16ComposedValueBridge`;
* `h = depth_out` (FINAL): the inner value table `section16ComposedFinalEval`
  BRANCHED by `ξ_in`, which lands directly in `inner.targetDomain.Value`.

Both `i_out` and `ξ_in` are recovered EXACTLY from the final composed `Ω`-branch
`(restrictLeafInOmega leaf).2 : [degleft_out] × Ω_in` (not via the lossy
`section16RecoverOuterIndex` fallback).  The final `ξ_in`-branched level encodes the
inner sat: "all final-`ξ_in` leaves agree on the
inner root" ⟺ inner-value tree-consistency ⟺ the inner-sat conjunct of
`section16ComposedSat` (via `section16InnerSatAt_treeConsistent_iff` and
`TreeConsistent.depth_one_all_agree`).  The composed `sat` predicate is exactly
tree-consistency of this table (see `sat_treeSat_iff`). -/
noncomputable def section16ComposedLeafEvalOf (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (sigmaA : (section16ComposedSigmaA input geom).Decoded)
    (leaf : ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Leaf)
    (h : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).depth) :
    input.numeric.inner.targetDomain.Value :=
  -- Recover the label-fiber final branch `⟨fiberIdx, ξ_in⟩` and the outer leaf prefix
  -- from the composed leaf (exactly, via `restrictLeafInOmega`).  The outgoing index
  -- `i_out` is then node-determined: `recover` of the outer prefix gives an outgoing
  -- index `i_rec` whose label `ξ_out = readerOmega(label(outEdges i_rec))` is the
  -- parent leaf label, and `section16ComposedFiberToIndex ξ_out fiberIdx` selects which
  -- of the `outLabelMultiplicity` edges with that label: a function of the outer prefix
  -- and the fiber index, not of the full graph label (paper step 8, regular form of `Ω_{ξ_out}`).
  let restricted :=
    (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega
      (section16ComposedTreeBranch input geom) leaf
  let outerLeaf := restricted.1
  let fiberIdx := restricted.2.1
  let xi_in := restricted.2.2
  let i_rec := section16RecoverOuterIndex input geom tupleD a.1 outerLeaf
  let xi_out := geom.readerOmega (geom.outerTuple tupleD)
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
      ((geom.outEdges (geom.outerTuple tupleD) a.1) i_rec).1)
  let i_out := section16ComposedFiberToIndex input geom tupleD a.1 xi_out fiberIdx
  -- `h : Fin (depth_out + 1)`: outer path level (`h < depth_out`) vs the final
  -- inner `ξ_in`-branched level (`h = depth_out`).
  if hlt : h.1 < input.numeric.outer.params.depth then
    section16ComposedValueBridge input geom
      (section16ComposedPathEval input geom tupleD a sigmaA i_out xi_in ⟨h.1, hlt⟩)
  else
    section16ComposedFinalEval input geom tupleD a sigmaA i_out xi_in
/-- **The ancestor point-spec `P_{a,ξ}(h)` of the composed
tree** (paper §16 step 8).  The argument `h : Fin (depth_out + 1)`
addresses the composed tree's prefix (`h < depth_out`) and final (`h = depth_out`) levels:

* **prefix (`h < depth_out`)**: the inner Def-7.5(4) target-eval point
  `inner.targetEvalPoints tupleIn b_in (edgeSlot …)` at which the inner projection `m =
  innerProj a_in (restrict σ i_out) ξ_in` is read to give the path-eval `Q_ξ(P_{a,ξ}(h))`.
  Mirrors EXACTLY `section16ComposedPathEval`'s `innerEvalAtSlot`/`edgeSlot` structure, so
  the composed `GraphLabelEvalLaw` reduces (via `innerEvalAtSlot_eq` + `eval_targetEvalPoints`
  + `targetValueEquiv_factors`) to `m.1 (pointSpec) = m.1 (inner.targetEvalPoints …)`;
* **final (`h = depth_out`)**: the inner reader's own ancestor point
  `input.innerTree.pointSpec tupleIn a_in (innerLeaf ξ_in) ⟨0⟩` (the inner Def-7.5(3)
  field), at which the inner graph-label law `RMRPRTreeReaderGraphLabelEvalLaw` reads the
  inner projection to give the final inner value table `section16ComposedFinalEval`.

`(i_out, fiberIdx, ξ_in)` are recovered from the leaf EXACTLY as in
`section16ComposedLeafEvalOf` (node-determined `i_out`, no lossy fallback affecting the
queried leaves).  The inner B-vertex `b_in` is supplied by `geom.innerBNonempty`; by
`inner.targetEvalPoints_bIndep` the prefix point is independent of that choice. -/
noncomputable def section16ComposedPointSpec (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (leaf : ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Leaf)
    (h : Fin (section16ComposedAlgorithm input geom).params.depth) :
    input.numeric.inner.targetDomain.Point :=
  -- Recover `(outerLeaf, fiberIdx, ξ_in)` and the node-determined index `i_out`, exactly
  -- as in `section16ComposedLeafEvalOf`.
  let restricted :=
    (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega
      (section16ComposedTreeBranch input geom) leaf
  let outerLeaf := restricted.1
  let fiberIdx := restricted.2.1
  let xi_in := restricted.2.2
  let i_rec := section16RecoverOuterIndex input geom tupleD a.1 outerLeaf
  let xi_out := geom.readerOmega (geom.outerTuple tupleD)
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
      ((geom.outEdges (geom.outerTuple tupleD) a.1) i_rec).1)
  let i_out := section16ComposedFiberToIndex input geom tupleD a.1 xi_out fiberIdx
  let e_out := ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1
  let b_out := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right e_out
  let tupleIn := section16QueriedPoints input geom tupleD b_out
  if hlt : h.1 < input.numeric.outer.params.depth then
    -- prefix level: the inner Def-7.5(4) target-eval point at the edge-path slot.
    input.numeric.inner.targetEvalPoints tupleIn
      ((geom.innerBEquiv tupleIn).symm (Classical.choice geom.innerBNonempty))
      (section16EdgeSlot input (geom.edgePathSlot (geom.outerTuple tupleD) e_out ⟨h.1, hlt⟩))
  else
    -- final level: the inner reader's own ancestor point at the inner leaf carrying `ξ_in`.
    input.innerTree.pointSpec tupleIn
      ((geom.innerAEquiv tupleIn).symm a.2)
      (section16ComposedInnerLeafAt input geom tupleD b_out a.2 xi_in)
      ⟨0, by rw [input.numeric.inner.depth_eq_one]; exact Nat.one_pos⟩


/-- **Def 7.5(4) tuple-evaluation law** for the composed reader: the right
evaluator reads a decoded target message at the composed query points, transported
through the composed `valueEquiv = targetValueEquiv`. -/
theorem section16ComposedEval_targetEvalPoints (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin (section16ComposedAlgorithm input geom).tupleCount →
      Fin (section16ComposedAlgorithm input geom).tupleArity →
      (section16ComposedAlgorithm input geom).sourceDomain.Point)
    (b : ((section16ComposedAlgorithm input geom).instanceOf tupleD).evalGraph.graph.B)
    (σ : (section16ComposedAlgorithm input geom).targetDomain.Decoded)
    (q : Fin (section16ComposedAlgorithm input geom).tupleArity) :
    ((section16ComposedAlgorithm input geom).instanceOf tupleD).evalGraph.eval b σ q =
      geom.targetValueEquiv (σ.1 (section16ComposedTargetEvalPoints input geom tupleD b q)) := by
  -- The composed evaluator is the inner RM-RPR right evaluator carried across the
  -- composed value identification (paper step 7): `eval b σ q = composedValueEquiv (inner.eval
  -- b_in σ slot)`.  The inner Def-7.5(4) law (`eval_targetEvalPoints`) rewrites the inner
  -- eval to `inner.targetEvalValueEquiv tupleIn (σ.1 (inner.targetEvalPoints …))`.  The
  -- composed query point is that inner point.  Finally `targetValueEquiv_factors` matches the
  -- composed value identification (`composedValueEquiv = innerValueEquiv ∘
  -- outerTree.valueEquiv`) with the declared composed reader `valueEquiv = targetValueEquiv`.
  show section16ComposedEval input geom tupleD b σ q =
    geom.targetValueEquiv (σ.1 (section16ComposedTargetEvalPoints input geom tupleD b q))
  unfold section16ComposedEval section16ComposedTargetEvalPoints
  show geom.composedValueEquiv
      ((input.numeric.inner.instanceOf
          (section16QueriedPoints input geom tupleD b.1)).evalGraph.base.eval
        ((geom.innerBEquiv (section16QueriedPoints input geom tupleD b.1)).symm b.2) σ
        (section16VertexSlot input q)) = _
  rw [input.numeric.inner.eval_targetEvalPoints
      (section16QueriedPoints input geom tupleD b.1)
      ((geom.innerBEquiv (section16QueriedPoints input geom tupleD b.1)).symm b.2)
      σ (section16VertexSlot input q)]
  rw [geom.targetValueEquiv_factors (section16QueriedPoints input geom tupleD b.1)
    (σ.1 (input.numeric.inner.targetEvalPoints
      (section16QueriedPoints input geom tupleD b.1)
      ((geom.innerBEquiv (section16QueriedPoints input geom tupleD b.1)).symm b.2)
      (section16VertexSlot input q)))]
  rfl

/-- **Prefix value-collapse algebra.**  For any inner-target decoded
message `m`, inner queried tuple `tupleIn`, inner B-vertex `b_in`, and inner slot `j`, the
inner Def-7.5(4) value table reading `m` at slot `j` (the `innerEvalAtSlot`/`innerValueEquiv`
structure of `section16ComposedPathEval`), transported across the composed value bridge,
collapses to `m.1` evaluated at the inner target-eval point.  This is the algebra
behind the composed `GraphLabelEvalLaw` prefix case: `bridge(innerValueEquiv(innerEvalAtSlot
tupleIn m j)) = m.1 (inner.targetEvalPoints tupleIn b_in j)`, via `innerEvalAtSlot_eq` +
`eval_targetEvalPoints` + `targetValueEquiv_factors`. -/
theorem section16ComposedPrefixValue_collapse (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleIn : Fin input.numeric.inner.tupleCount → Fin input.numeric.inner.tupleArity →
      input.numeric.inner.sourceDomain.Point)
    (m : input.numeric.inner.targetDomain.Decoded)
    (b_in : (input.numeric.inner.instanceOf tupleIn).evalGraph.base.graph.B)
    (j : Fin input.numeric.inner.tupleArity) :
    section16ComposedValueBridge input geom
        (geom.innerValueEquiv (geom.innerEvalAtSlot tupleIn m j)) =
      m.1 (input.numeric.inner.targetEvalPoints tupleIn b_in j) := by
  -- `innerEvalAtSlot tupleIn m j = inner.eval b_in m j` (b-free named evaluator)
  rw [geom.innerEvalAtSlot_eq tupleIn b_in m j]
  -- `inner.eval b_in m j = inner.targetEvalValueEquiv tupleIn (m.1 (inner.targetEvalPoints …))`
  rw [input.numeric.inner.eval_targetEvalPoints tupleIn b_in m j]
  -- `bridge x = targetValueEquiv.symm (valueEquiv x)`; with `targetValueEquiv_factors`,
  -- `valueEquiv (innerValueEquiv (targetEvalValueEquiv tupleIn y)) = targetValueEquiv y`.
  show geom.targetValueEquiv.symm (input.outerTree.valueEquiv
      (geom.innerValueEquiv (input.numeric.inner.targetEvalValueEquiv tupleIn
        (m.1 (input.numeric.inner.targetEvalPoints tupleIn b_in j))))) = _
  rw [← geom.targetValueEquiv_factors tupleIn
    (m.1 (input.numeric.inner.targetEvalPoints tupleIn b_in j))]
  rw [Equiv.symm_apply_apply]

/-- Convert an extended (`extendOneLevelInOmega`) tree node at a depth `≤ depth_out`
to the underlying outer-tree node.  The extended tree's branches at every level
`< depth_out` are the outer branches (`extendOneLevelInOmega` only changes the
final level), so a node prefix that does not reach the final level is exactly an
outer-tree node prefix.  At the final level (depth `= depth_out + 1`) there is no
outer node, so we fall back to an arbitrary outer node; the §16 forward proof only
ever feeds depths `≤ depth_out` (the `TreeConsistent` range `Fin (depth_out+1)`). -/
noncomputable def section16ExtNodeToOuter (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (n : ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Node) :
    (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).Node := by
  classical
  let : Nonempty (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).Node :=
    ⟨⟨⟨0, Nat.succ_pos _⟩, fun j => absurd j.2 (Nat.not_lt_zero _)⟩⟩
  refine
    if hle : n.1.1 ≤ (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).depth then
      ⟨⟨n.1.1, Nat.lt_succ_of_le hle⟩, fun j => ?_⟩
    else
      Classical.arbitrary _
  -- `j.1 < n.1.1 ≤ depth_out`, so the extended branch at level `j` is the outer branch.
  have hlt : j.1 < (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).depth :=
    Nat.lt_of_lt_of_le j.2 hle
  have hval := n.2 j
  simpa only [RegularTreeShape.extendOneLevelInOmega, hlt, dite_eq_left] using hval

/-- The extended node on a leaf path at depth `h ≤ depth_out` converts to the outer
node on the underlying outer leaf path at the same depth.  This structural identity is
used in the §16 forward direction (`sat → TreeConsistent`). -/
theorem section16ExtNodeToOuter_nodeAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (outerLeaf : (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).Leaf)
    (branch : section16ComposedTreeBranch input geom)
    (h : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).depth) :
    section16ExtNodeToOuter input geom tupleD a_out
        (((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendOneLevelInOmega
            (section16ComposedTreeBranch input geom)).nodeAt
          ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendLeafInOmega
            (section16ComposedTreeBranch input geom) outerLeaf branch)
          ⟨h.1, Nat.lt_succ_of_lt h.2⟩) =
      (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).nodeAt outerLeaf
        ⟨h.1, h.2⟩ := by
  classical
  have hle : h.1 ≤ (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).depth :=
    Nat.le_of_lt_succ h.2
  unfold section16ExtNodeToOuter
  simp only [RegularTreeShape.nodeAt]
  refine Eq.trans (dite_eq_left hle) ?_
  refine Sigma.ext rfl ?_
  apply heq_of_eq
  funext j
  have hlt : j.1 < (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).depth :=
    Nat.lt_of_lt_of_le j.2 hle
  simp only [RegularTreeShape.extendLeafInOmega, RegularTreeShape.extendOneLevelInOmega,
    hlt, dite_eq_left, eq_mp_eq_cast, eq_mpr_eq_cast, id]
  apply eq_of_heq
  exact (cast_heq _ _).trans (cast_heq _ _)

/-- Embed an outer-tree node `⟨h, p⟩` (depth `h ≤ depth_out`) into the extended
(`extendOneLevelInOmega`) tree at the SAME prefix.  At every level `< depth_out` the
extended branch IS the outer branch, so the outer prefix `p` reinterprets directly;
this is the section of `section16ExtNodeToOuter` on prefix nodes. -/
noncomputable def section16OuterNodeToExt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (n : (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).Node) :
    ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Node := by
  classical
  refine ⟨⟨n.1.1, ?_⟩, fun j => ?_⟩
  · rw [RegularTreeShape.extendOneLevelInOmega_depth]
    exact Nat.lt_succ_of_lt n.1.2
  · -- `j.1 < n.1.1 ≤ depth_out`: the extended branch at level `j` is the outer branch.
    have hlt : j.1 < (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).depth :=
      Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ n.1.2)
    have hval := n.2 ⟨j.1, j.2⟩
    simpa only [RegularTreeShape.extendOneLevelInOmega, hlt, dite_eq_left] using hval

/-- The image-leaf extended node at depth `h` equals `section16OuterNodeToExt` of the
outer node on the underlying outer leaf path at the same depth.  This section
identity is used in the §16 backward `hpath` recovery. -/
theorem section16OuterNodeToExt_nodeAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (outerLeaf : (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).Leaf)
    (branch : section16ComposedTreeBranch input geom)
    (h : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).depth) :
    section16OuterNodeToExt input geom tupleD a_out
        ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).nodeAt outerLeaf
          ⟨h.1, h.2⟩) =
      ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendOneLevelInOmega
          (section16ComposedTreeBranch input geom)).nodeAt
        ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendLeafInOmega
          (section16ComposedTreeBranch input geom) outerLeaf branch)
        ⟨h.1, Nat.lt_succ_of_lt h.2⟩ := by
  classical
  refine Sigma.ext rfl ?_
  apply heq_of_eq
  funext j
  have hle : h.1 ≤ (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).depth :=
    Nat.le_of_lt_succ h.2
  have hlt : j.1 < (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).depth :=
    Nat.lt_of_lt_of_le j.2 hle
  simp only [section16OuterNodeToExt, RegularTreeShape.nodeAt, RegularTreeShape.extendLeafInOmega,
    RegularTreeShape.extendOneLevelInOmega, hlt, dite_eq_left, eq_mpr_eq_cast]

/-- **Image-leaf recovered index identity.**  The outgoing index recovered by
`section16ComposedLeafEvalOf` at the image leaf `section16ComposedOmegaToLeaf
⟨i_orig, ξ_in⟩` is exactly `i_orig`.  This is the node-determined recovery of the
label-fiber design: `restrictLeafInOmega` recovers the outer prefix `outerLeafAtIndex
i_orig` and the fiber-index `indexToFiber a.1 i_orig`; the recovered label
`readerOmega(label(outEdges(recover(outerLeafAtIndex i_orig))))` equals `i_orig`'s own
label (`section16RecoverOuterIndex_label_eq`), and the fiber index round-trip
(`section16ComposedFiberToIndex_indexToFiber_eq`) returns `i_orig`. -/
theorem section16ComposedLeafEvalOf_recoveredIndex_eq (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (i_orig : Fin input.numeric.outer.params.degLeft) :
    section16ComposedFiberToIndex input geom tupleD a.1
        (geom.readerOmega (geom.outerTuple tupleD)
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
            ((geom.outEdges (geom.outerTuple tupleD) a.1)
              (section16RecoverOuterIndex input geom tupleD a.1
                (section16OuterLeafAtIndex input geom tupleD a.1 i_orig))).1))
        (section16ComposedIndexToFiber input geom tupleD a.1 i_orig)
      = i_orig := by
  classical
  -- Rewrite the keying label `label(outEdges(recover(outerLeafAtIndex i_orig)))` to
  -- `i_orig`'s own label, then apply the fiber index round-trip.
  rw [section16RecoverOuterIndex_label_eq input geom tupleD a.1 i_orig]
  exact section16ComposedFiberToIndex_indexToFiber_eq input geom tupleD a.1 i_orig

/-- The depth-`h` entry of `section16ComposedLeafEvalOf` at an image leaf
`section16ComposedOmegaToLeaf … ⟨i_out, ξ_in⟩` in the PREFIX range `h < depth_out`
is the bridged composed path-eval at `⟨i_out, ξ_in⟩`.  The outer prefix recovers
`outerLeafAtIndex i_out` and the fiber-index `indexToFiber i_out`, and the
node-determined recovery (`section16ComposedLeafEvalOf_recoveredIndex_eq`) returns the
original `i_out` exactly, so the path-eval is at the original index. -/
theorem section16ComposedLeafEvalOf_omegaToLeaf_prefix (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (σ : (section16ComposedSigmaA input geom).Decoded)
    (i_out : Fin input.numeric.outer.params.degLeft) (xi_in : geom.innerOmega)
    (h : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).depth)
    (hlt : h.1 < input.numeric.outer.params.depth) :
    section16ComposedLeafEvalOf input geom tupleD a σ
        (section16ComposedOmegaToLeaf input geom tupleD a ⟨i_out, xi_in⟩) h =
      section16ComposedValueBridge input geom
        (section16ComposedPathEval input geom tupleD a σ i_out xi_in ⟨h.1, hlt⟩) := by
  unfold section16ComposedLeafEvalOf section16ComposedOmegaToLeaf
  rw [dite_eq_left hlt]
  -- Recover the outer prefix `outerLeafAtIndex i_out` (fst) and the final branch
  -- `⟨indexToFiber i_out, ξ_in⟩` (snd) from the image leaf.
  rw [(input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega_extendLeafInOmega_fst
      (section16ComposedTreeBranch input geom)
      (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
      ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩,
    (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega_extendLeafInOmega_snd
      (section16ComposedTreeBranch input geom)
      (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
      ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩]
  -- The recovered outgoing index is `i_out` exactly (node-determined recovery).
  rw [section16ComposedLeafEvalOf_recoveredIndex_eq input geom tupleD a i_out]

/-- The depth-`depth_out` (FINAL) entry of `section16ComposedLeafEvalOf` at an image
leaf `section16ComposedOmegaToLeaf … ⟨i_out, ξ_in⟩` is the inner final-eval at the
recovered `⟨i_out, ξ_in⟩`.  (`restrictLeafInOmega` recovers the full final branch.) -/
theorem section16ComposedLeafEvalOf_omegaToLeaf_final (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (σ : (section16ComposedSigmaA input geom).Decoded)
    (i_out : Fin input.numeric.outer.params.degLeft) (xi_in : geom.innerOmega)
    (h : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).depth)
    (hge : ¬ h.1 < input.numeric.outer.params.depth) :
    section16ComposedLeafEvalOf input geom tupleD a σ
        (section16ComposedOmegaToLeaf input geom tupleD a ⟨i_out, xi_in⟩) h =
      section16ComposedFinalEval input geom tupleD a σ i_out xi_in := by
  unfold section16ComposedLeafEvalOf section16ComposedOmegaToLeaf
  rw [dite_eq_right hge]
  -- Recover the outer prefix (fst) + final branch (snd), then the node-determined
  -- recovered outgoing index is `i_out` exactly (`…_recoveredIndex_eq`).
  rw [(input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega_extendLeafInOmega_fst
      (section16ComposedTreeBranch input geom)
      (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
      ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩,
    (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega_extendLeafInOmega_snd
      (section16ComposedTreeBranch input geom)
      (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
      ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩]
  rw [section16ComposedLeafEvalOf_recoveredIndex_eq input geom tupleD a i_out]

/-- **The composed `pointSpec` at an image leaf, PREFIX case.**
At the image leaf `section16ComposedOmegaToLeaf … ⟨i_out, ξ_in⟩` with `h < depth_out`,
`section16ComposedPointSpec` is the inner Def-7.5(4) target-eval point at the
edge-path slot of the outgoing edge `outEdges i_out`.  Mirrors
`section16ComposedLeafEvalOf_omegaToLeaf_prefix`: the outer prefix and final branch are
recovered exactly, and the node-determined recovered index is `i_out`. -/
theorem section16ComposedPointSpec_omegaToLeaf_prefix (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (i_out : Fin input.numeric.outer.params.degLeft) (xi_in : geom.innerOmega)
    (h : Fin (section16ComposedAlgorithm input geom).params.depth)
    (hlt : h.1 < input.numeric.outer.params.depth) :
    section16ComposedPointSpec input geom tupleD a
        (section16ComposedOmegaToLeaf input geom tupleD a ⟨i_out, xi_in⟩) h =
      input.numeric.inner.targetEvalPoints
        (section16QueriedPoints input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
            ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1))
        ((geom.innerBEquiv (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
              ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1))).symm
          (Classical.choice geom.innerBNonempty))
        (section16EdgeSlot input (geom.edgePathSlot (geom.outerTuple tupleD)
          ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1 ⟨h.1, hlt⟩)) := by
  unfold section16ComposedPointSpec section16ComposedOmegaToLeaf
  rw [dite_eq_left hlt]
  rw [(input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega_extendLeafInOmega_fst
      (section16ComposedTreeBranch input geom)
      (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
      ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩,
    (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega_extendLeafInOmega_snd
      (section16ComposedTreeBranch input geom)
      (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
      ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩]
  rw [section16ComposedLeafEvalOf_recoveredIndex_eq input geom tupleD a i_out]

/-- **The composed `pointSpec` at an image leaf, FINAL case.**
At the image leaf `section16ComposedOmegaToLeaf … ⟨i_out, ξ_in⟩` with `h = depth_out`,
`section16ComposedPointSpec` is the inner reader's own ancestor point at the inner
leaf carrying `ξ_in`.  Mirrors `section16ComposedLeafEvalOf_omegaToLeaf_final`. -/
theorem section16ComposedPointSpec_omegaToLeaf_final (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (i_out : Fin input.numeric.outer.params.degLeft) (xi_in : geom.innerOmega)
    (h : Fin (section16ComposedAlgorithm input geom).params.depth)
    (hge : ¬ h.1 < input.numeric.outer.params.depth) :
    section16ComposedPointSpec input geom tupleD a
        (section16ComposedOmegaToLeaf input geom tupleD a ⟨i_out, xi_in⟩) h =
      input.innerTree.pointSpec
        (section16QueriedPoints input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
            ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1))
        ((geom.innerAEquiv (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
              ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1))).symm a.2)
        (section16ComposedInnerLeafAt input geom tupleD
          ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
            ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1) a.2 xi_in)
        ⟨0, by rw [input.numeric.inner.depth_eq_one]; exact Nat.one_pos⟩ := by
  unfold section16ComposedPointSpec section16ComposedOmegaToLeaf
  rw [dite_eq_right hge]
  rw [(input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega_extendLeafInOmega_fst
      (section16ComposedTreeBranch input geom)
      (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
      ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩,
    (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega_extendLeafInOmega_snd
      (section16ComposedTreeBranch input geom)
      (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
      ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩]
  rw [section16ComposedLeafEvalOf_recoveredIndex_eq input geom tupleD a i_out]

/-- **Distinctness of the composed ancestor points at coordinate `0`.**
At the image leaf `section16ComposedOmegaToLeaf … ⟨i_out, ξ_in⟩` of a depth-`depth_out + 1`
composition with `depth_out = 1`, the two composed ancestor points the §9.3 reconstruction reads —
the PREFIX point at slot `⟨0⟩` (the inner Def-7.5(4) `targetEvalPoints`) and the FINAL point at
slot `⟨1⟩` (the inner reader's own `pointSpec`) — differ, given the inner point
distinctness `hInnerNe` at exactly those inner points.  Proved by rewriting slot `⟨0⟩` via
`section16ComposedPointSpec_omegaToLeaf_prefix` and slot `⟨1⟩` via `…_final`, leaving `hInnerNe`.
For the §9.5 construction, `hInnerNe` is the §9.2 inner reader's distinctness
`switchBundleLPR.pointSpec ≠ targetEvalPoints`, which follows from the §10 geometry. -/
theorem section16ComposedPointSpec_omegaToLeaf_coord0_ne (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (i_out : Fin input.numeric.outer.params.degLeft) (xi_in : geom.innerOmega)
    (h0 : Fin (section16ComposedAlgorithm input geom).params.depth)
    (h1 : Fin (section16ComposedAlgorithm input geom).params.depth)
    (hdepth_out : input.numeric.outer.params.depth = 1)
    (hh0 : h0.1 = 0) (hh1 : h1.1 = 1)
    (hInnerNe :
      input.numeric.inner.targetEvalPoints
          (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
              ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1))
          ((geom.innerBEquiv (section16QueriedPoints input geom tupleD
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
                ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1))).symm
            (Classical.choice geom.innerBNonempty))
          (section16EdgeSlot input (geom.edgePathSlot (geom.outerTuple tupleD)
            ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1
            ⟨h0.1, by rw [hh0, hdepth_out]; exact Nat.one_pos⟩)) ≠
        input.innerTree.pointSpec
          (section16QueriedPoints input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
              ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1))
          ((geom.innerAEquiv (section16QueriedPoints input geom tupleD
              ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
                ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1))).symm a.2)
          (section16ComposedInnerLeafAt input geom tupleD
            ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
              ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1) a.2 xi_in)
          ⟨0, by rw [input.numeric.inner.depth_eq_one]; exact Nat.one_pos⟩) :
    section16ComposedPointSpec input geom tupleD a
        (section16ComposedOmegaToLeaf input geom tupleD a ⟨i_out, xi_in⟩) h0 ≠
      section16ComposedPointSpec input geom tupleD a
        (section16ComposedOmegaToLeaf input geom tupleD a ⟨i_out, xi_in⟩) h1 := by
  have hlt0 : h0.1 < input.numeric.outer.params.depth := by rw [hh0, hdepth_out]; exact Nat.one_pos
  have hge1 : ¬ h1.1 < input.numeric.outer.params.depth := by rw [hh1, hdepth_out]; exact lt_irrefl 1
  rw [section16ComposedPointSpec_omegaToLeaf_prefix input geom tupleD a i_out xi_in h0 hlt0,
    section16ComposedPointSpec_omegaToLeaf_final input geom tupleD a i_out xi_in h1 hge1]
  exact hInnerNe

/-- Two extended leaves sharing the SAME outer leaf agree on their depth-`depth_out`
node (the final node prefix excludes the final `Ω`-branch, so it depends only on the
outer prefix).  The depth index used is `⟨depth_out, …⟩` in the extended tree (`Fin
(depth_out + 1)`), via `treeShape_depth_eq`. -/
theorem section16ExtFinalNode_eq (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (outerLeaf : (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).Leaf)
    (b b' : section16ComposedTreeBranch input geom)
    (hfin : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).depth) :
    ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).nodeAt
        ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendLeafInOmega
          (section16ComposedTreeBranch input geom) outerLeaf b)
        ⟨hfin.1, Nat.lt_succ_of_lt hfin.2⟩ =
      ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).nodeAt
        ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendLeafInOmega
          (section16ComposedTreeBranch input geom) outerLeaf b')
        ⟨hfin.1, Nat.lt_succ_of_lt hfin.2⟩ := by
  classical
  refine Sigma.ext rfl ?_
  apply heq_of_eq
  funext j
  -- `j.1 < hfin.1 ≤ depth_out`, so both leaves read the same outer branch at level `j`.
  simp only [RegularTreeShape.nodeAt]
  have hle : hfin.1 ≤ (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).depth :=
    Nat.le_of_lt_succ hfin.2
  have hlt : j.1 < (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).depth :=
    Nat.lt_of_lt_of_le j.2 hle
  simp only [RegularTreeShape.extendLeafInOmega, RegularTreeShape.extendOneLevelInOmega,
    hlt, dite_eq_left, eq_mpr_eq_cast]

/-- The two `section16ComposedFinalEval` values at the SAME outgoing index `i_out`
and inner branches `ξ_in, ξ_in'` are equal, given the extended tree's consistency.
The image leaves `section16ComposedOmegaToLeaf ⟨i_out, ξ_in⟩` and
`⟨i_out, ξ_in'⟩` share the same depth-`depth_out` final node (same outer leaf), so
`hTC.nodeVal_spec` forces both final-level values equal. -/
theorem section16ComposedFinalEval_const_of_treeConsistent (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (σ : (section16ComposedSigmaA input geom).Decoded)
    (hTC : TreeConsistent
      ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom))
      (section16ComposedLeafEvalOf input geom tupleD a σ))
    (i_out : Fin input.numeric.outer.params.degLeft) (xi_in xi_in' : geom.innerOmega) :
    section16ComposedFinalEval input geom tupleD a σ i_out xi_in =
      section16ComposedFinalEval input geom tupleD a σ i_out xi_in' := by
  classical
  obtain ⟨nodeVal, hagree⟩ := hTC
  -- The final depth index `⟨depth_out, …⟩` in the extended tree (`Fin (depth_out+1)`).
  set dext := ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
    (section16ComposedTreeBranch input geom)).depth with hdext
  have hfinlt : (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).depth < dext := by
    rw [hdext, RegularTreeShape.extendOneLevelInOmega_depth]
    exact Nat.lt_succ_self _
  set hfin : Fin dext :=
    ⟨(input.outerTree.treeShape (geom.outerTuple tupleD) a.1).depth, hfinlt⟩ with hhfin
  have hge : ¬ hfin.1 < input.numeric.outer.params.depth := by
    rw [hhfin]
    simp only [not_lt]
    rw [input.outerTree.treeShape_depth_eq (geom.outerTuple tupleD) a.1]
  -- Both image leaves evaluate (at the final level) to their `FinalEval`.
  have hL := section16ComposedLeafEvalOf_omegaToLeaf_final input geom tupleD a σ i_out xi_in hfin hge
  have hL' := section16ComposedLeafEvalOf_omegaToLeaf_final input geom tupleD a σ i_out xi_in' hfin hge
  -- `hagree` pins both to `nodeVal (final node)`; the final nodes coincide.
  have hnode := hagree (section16ComposedOmegaToLeaf input geom tupleD a ⟨i_out, xi_in⟩) hfin
  have hnode' := hagree (section16ComposedOmegaToLeaf input geom tupleD a ⟨i_out, xi_in'⟩) hfin
  rw [hL] at hnode
  rw [hL'] at hnode'
  rw [hnode, hnode']
  -- The two final nodes are equal (same outer leaf `OuterLeafAtIndex i_out`).  The
  -- label-fiber branches `⟨indexToFiber i_out, ξ_in⟩, ⟨indexToFiber i_out, ξ_in'⟩` differ
  -- only in the final inner label, which the depth-`depth_out` node ignores.
  unfold section16ComposedOmegaToLeaf
  exact congrArg nodeVal
    (section16ExtFinalNode_eq input geom tupleD a.1
      (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
      ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩
      ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in'⟩ hfin)

/-- Extract the inner-sat conjunct (1) of `section16ComposedSat` from a
tree-consistent extended composed table.  For each
outgoing index `i_out`, the FINAL `ξ_in`-branched level of the extended tree
yields "all inner leaves agree on the inner root value", which by
`section16InnerSatAt_treeConsistent_iff` + `treeConsistent_of_depth_one_all_agree`
(inner depth-1) is exactly `section16InnerSatAt`. -/
theorem section16ComposedSat_innerSat_of_treeConsistent (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin (section16ComposedAlgorithm input geom).tupleCount →
      Fin (section16ComposedAlgorithm input geom).tupleArity →
      (section16ComposedAlgorithm input geom).sourceDomain.Point)
    (a : ((section16ComposedAlgorithm input geom).instanceOf tupleD).evalGraph.graph.A)
    (σ : ((section16ComposedAlgorithm input geom).instanceOf tupleD).SigmaA.Decoded)
    (hTC : TreeConsistent
      ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom))
      (section16ComposedLeafEvalOf input geom tupleD a σ)) :
    ∀ i_out : Fin input.numeric.outer.params.degLeft,
      section16InnerSatAt input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1) a.2
        (section16RestrictSigmaA input geom σ i_out) := by
  classical
  intro i_out
  set b_out :=
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
      ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1 with hb_out
  -- Reduce to inner-value tree-consistency via the inner Def-7.5(1) law.
  refine (section16InnerSatAt_treeConsistent_iff input geom tupleD b_out a.2
    (section16RestrictSigmaA input geom σ i_out)).mpr ?_
  -- The inner tree is depth-1; suffices: all inner leaves agree at the root.
  refine treeConsistent_of_depth_one_all_agree
    (section16InnerTreeShapeAt_depth_eq_one input geom tupleD b_out a.2) ?_
  intro ξ ξ' hInnerLevel
  -- The inner tree is depth-1, so the depth index equals the root `⟨0, …⟩`.
  have hdone : (section16InnerTreeShapeAt input geom tupleD b_out a.2).depth = 1 :=
    section16InnerTreeShapeAt_depth_eq_one input geom tupleD b_out a.2
  have hroot : hInnerLevel =
      (⟨0, section16InnerTreeShapeAt_depth_pos input geom tupleD b_out a.2⟩ :
        Fin (section16InnerTreeShapeAt input geom tupleD b_out a.2).depth) := by
    apply Fin.ext
    have h2 : hInnerLevel.1 < 1 := hdone ▸ hInnerLevel.2
    omega
  rw [hroot]
  -- Every inner leaf is `section16ComposedInnerLeafAt … ξ_in` for some `ξ_in`
  -- (`section16ComposedInnerLeafAt_surjective`).
  obtain ⟨xi_in, rfl⟩ := section16ComposedInnerLeafAt_surjective input geom tupleD b_out a.2 ξ
  obtain ⟨xi_in', rfl⟩ := section16ComposedInnerLeafAt_surjective input geom tupleD b_out a.2 ξ'
  -- The inner value table at `section16ComposedInnerLeafAt … ξ_in` is the
  -- composed final-eval; two such are equal by the extended consistency.
  have heq := section16ComposedFinalEval_const_of_treeConsistent input geom tupleD a σ hTC
    i_out xi_in xi_in'
  -- `section16ComposedFinalEval … ξ_in` unfolds to the inner value table at the inner
  -- root level `⟨0, …⟩`; `b_out` here is definitionally the one in `FinalEval`.
  simpa only [section16ComposedFinalEval, hb_out] using heq

/-- **Inner sat ⟹ the composed final-eval is constant across inner branches.**  The
forward analogue of `section16ComposedFinalEval_const_of_treeConsistent`: given the
inner-sat conjunct (1) for `i_out`, the inner value table is tree-consistent (the
inner Def-7.5(1) law `section16InnerSatAt_treeConsistent_iff`), so by the inner
depth-1 "all leaves agree on the root" (`TreeConsistent.depth_one_all_agree`) the
inner-root value is the same for every inner leaf, hence
`section16ComposedFinalEval … ξ_in` does not depend on `ξ_in`.  This is what makes the §16
composed tree's final `Ω_in`-branched level tree-consistent. -/
theorem section16ComposedFinalEval_const_of_innerSat (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (σ : (section16ComposedSigmaA input geom).Decoded)
    (i_out : Fin input.numeric.outer.params.degLeft)
    (hInner : section16InnerSatAt input geom tupleD
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
        ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1) a.2
      (section16RestrictSigmaA input geom σ i_out))
    (xi_in xi_in' : geom.innerOmega) :
    section16ComposedFinalEval input geom tupleD a σ i_out xi_in =
      section16ComposedFinalEval input geom tupleD a σ i_out xi_in' := by
  classical
  set b_out :=
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
      ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1 with hb_out
  -- Inner sat ⟹ inner value table tree-consistent (the inner Def-7.5(1) law).
  have hTC : TreeConsistent (section16InnerTreeShapeAt input geom tupleD b_out a.2)
      (section16InnerLeafEvalAt input geom tupleD b_out a.2
        (section16RestrictSigmaA input geom σ i_out)) :=
    (section16InnerSatAt_treeConsistent_iff input geom tupleD b_out a.2
      (section16RestrictSigmaA input geom σ i_out)).mp hInner
  -- The inner tree is depth-1: all leaves agree on the root.
  have hdone : (section16InnerTreeShapeAt input geom tupleD b_out a.2).depth = 1 :=
    section16InnerTreeShapeAt_depth_eq_one input geom tupleD b_out a.2
  have hagree := hTC.depth_one_all_agree hdone
    (section16ComposedInnerLeafAt input geom tupleD b_out a.2 xi_in)
    (section16ComposedInnerLeafAt input geom tupleD b_out a.2 xi_in')
    ⟨0, section16InnerTreeShapeAt_depth_pos input geom tupleD b_out a.2⟩
  -- `section16ComposedFinalEval … ξ_in = section16InnerLeafEvalAt … (innerLeaf ξ_in) ⟨0,…⟩`.
  simpa only [section16ComposedFinalEval, section16InnerLeafEvalAt, hb_out] using hagree

/-- **The outer point-eval is the bridged inner final-eval.**  Given the
inner-sat conjunct (1) for `i_out`, the composed leaf point-evaluation (the OUTER
point-eval `section16ComposedLeafPointEval`, paper step 8 `h = depth_out`) equals the
inner final-eval value `section16ComposedFinalEval` (the INNER value table) transported
back through `section16ComposedValueBridge.symm`.  By Def 7.6(1), the
inner `evalPoint` is "the root opinion of any leaf"
(`RMRPRTreeReaderData.leafEvalOf_root_eq_evalPoint`), so under inner tree-consistency the
inner final value (read at any inner leaf root) carries the inner point-eval; the value
carriers reconcile through `Section16Geometry.targetValueEquiv_factors` (which factors
`targetValueEquiv` through `innerValueEquiv ∘ inner.targetEvalValueEquiv`), making
`bridge.symm (finalEval) = innerValueEquiv (evalPoint) = leafPointEval`. -/
theorem section16ComposedLeafPointEval_eq_bridge_finalEval (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (σ : (section16ComposedSigmaA input geom).Decoded)
    (i_out : Fin input.numeric.outer.params.degLeft)
    (xi_in : geom.innerOmega)
    (hInner : section16InnerSatAt input geom tupleD
      ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
        ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1) a.2
      (section16RestrictSigmaA input geom σ i_out)) :
    section16ComposedLeafPointEval input geom tupleD a σ i_out =
      (section16ComposedValueBridge input geom).symm
        (section16ComposedFinalEval input geom tupleD a σ i_out xi_in) := by
  classical
  set b_out :=
    (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
      ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1 with hb_out
  set tupleIn := section16QueriedPoints input geom tupleD b_out with htupleIn
  set a_in := (geom.innerAEquiv tupleIn).symm a.2 with ha_in
  set σ_in := section16InnerSigmaAAt input geom tupleD b_out
    (section16RestrictSigmaA input geom σ i_out) with hσ_in
  -- (1) inner sat ⟹ inner value tree-consistency (the inner Def-7.5(1) law).
  have hTCinner : TreeConsistent (section16InnerTreeShapeAt input geom tupleD b_out a.2)
      (section16InnerLeafEvalAt input geom tupleD b_out a.2
        (section16RestrictSigmaA input geom σ i_out)) :=
    (section16InnerSatAt_treeConsistent_iff input geom tupleD b_out a.2
      (section16RestrictSigmaA input geom σ i_out)).mp hInner
  -- (2) the inner root-opinion law (the Def-7.6(1) field `leafEvalOf_root_eq_evalPoint`) at the
  -- inner leaf `section16ComposedInnerLeafAt … ξ_in` and the inner root level `⟨0, …⟩`.
  have hroot := input.innerTree.leafEvalOf_root_eq_evalPoint tupleIn a_in σ_in hTCinner
    (section16ComposedInnerLeafAt input geom tupleD b_out a.2 xi_in)
    ⟨0, by
      rw [input.innerTree.treeShape_depth_eq, input.numeric.inner.depth_eq_one]
      exact Nat.one_pos⟩
  -- Abbreviate the inner final value `Q := leafEvalOf(innerLeaf, root)`; by definition
  -- `section16ComposedFinalEval … = Q` and `section16ComposedLeafPointEval … =
  -- innerValueEquiv (evalPoint a_in σ_in)`.
  set Q : input.numeric.inner.targetDomain.Value :=
    input.innerTree.leafEvalOf tupleIn a_in σ_in
      (section16ComposedInnerLeafAt input geom tupleD b_out a.2 xi_in)
      ⟨0, by
        rw [input.innerTree.treeShape_depth_eq, input.numeric.inner.depth_eq_one]
        exact Nat.one_pos⟩ with hQ
  -- The root law: `inner.targetEvalValueEquiv tupleIn Q = evalPoint a_in σ_in`.
  -- So `innerValueEquiv (evalPoint) = innerValueEquiv (targetEvalValueEquiv Q)`, which
  -- `targetValueEquiv_factors` makes `bridge.symm Q`.
  show geom.innerValueEquiv
      ((input.numeric.inner.instanceOf tupleIn).evalGraph.evalPoint a_in σ_in) =
    (section16ComposedValueBridge input geom).symm Q
  rw [← hroot]
  rw [section16ComposedValueBridge]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
  rw [geom.targetValueEquiv_factors tupleIn Q, Equiv.symm_apply_apply]

/-- A canonical extended leaf passing through an extended-tree node: the generic
`RegularTreeShape.nodeCanonicalLeaf` for the composed extended tree.  Its node at the
node's own depth is the node itself (`RegularTreeShape.nodeAt_nodeCanonicalLeaf`). -/
noncomputable def section16ComposedNodeCanonicalLeaf (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (node : ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Node) :
    ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Leaf :=
  ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
    (section16ComposedTreeBranch input geom)).nodeCanonicalLeaf node

/-- **Unified node-factoring of the composed leaf-eval (paper step 8 forward).**  For
EVERY leaf `ξ` and depth `h`, the composed leaf-eval factors through the depth-`h`
OUTER node on `ξ`'s outer prefix: `leafEvalOf ξ h = bridge(nodeValOut(nodeAt(outerLeaf
ξ) ⟨h.1⟩))`, where `outerLeaf ξ = (restrictLeafInOmega ξ).1`.  This is the label-fiber
node-determinacy core:
* PREFIX (`h < depth_out`): the value is `bridge(pathEval i_out ξ_in ⟨h⟩)`; `hpath`
  rewrites `pathEval` to `nodeValOut(nodeAt(outerLeafAtIndex i_out) ⟨h⟩)`, and
  `section16ComposedRecoveredIndex_outerLeaf_eq` (node-determinacy) gives
  `outerLeafAtIndex i_out = outerLeaf ξ`.
* FINAL (`h = depth_out`): the value is `finalEval i_out ξ_in`;
  `section16ComposedLeafPointEval_eq_bridge_finalEval` (using `hInner`) gives
  `finalEval = bridge(leafPointEval i_out)`, and `hleaf` rewrites it to `nodeValOut(nodeAt(outerLeafAtIndex i_out)
  ⟨depth_out⟩)`, again node-determined to `outerLeaf ξ`.
Since the value depends ONLY on the depth-`h` outer node of `ξ`'s prefix, it is
constant across leaves sharing that node — which closes the forward agreement. -/
theorem section16ComposedLeafEvalOf_factors (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (σ : (section16ComposedSigmaA input geom).Decoded)
    (hInner : ∀ i_out : Fin input.numeric.outer.params.degLeft,
      section16InnerSatAt input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1) a.2
        (section16RestrictSigmaA input geom σ i_out))
    (nodeValOut : (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).Node →
      input.numeric.outer.targetDomain.Value)
    (hpath : ∀ (i_out : Fin input.numeric.outer.params.degLeft) (xi_in : geom.innerOmega)
        (h : Fin input.numeric.outer.params.depth),
      section16ComposedPathEval input geom tupleD a σ i_out xi_in h =
        nodeValOut ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).nodeAt
          (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
          ⟨h.1, by
            rw [input.outerTree.treeShape_depth_eq (geom.outerTuple tupleD) a.1]
            exact Nat.lt_succ_of_lt h.2⟩))
    (hleaf : ∀ i_out : Fin input.numeric.outer.params.degLeft,
      section16ComposedLeafPointEval input geom tupleD a σ i_out =
        nodeValOut ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).nodeAt
          (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
          ⟨(input.outerTree.treeShape (geom.outerTuple tupleD) a.1).depth,
            Nat.lt_succ_self _⟩))
    (ξ : ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Leaf)
    (h : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).depth) :
    section16ComposedLeafEvalOf input geom tupleD a σ ξ h =
      section16ComposedValueBridge input geom
        (nodeValOut ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).nodeAt
          ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega
            (section16ComposedTreeBranch input geom) ξ).1
          ⟨h.1, h.2⟩)) := by
  classical
  set outerLeaf := ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega
    (section16ComposedTreeBranch input geom) ξ).1 with houterLeaf
  set fiberIdx := ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega
    (section16ComposedTreeBranch input geom) ξ).2.1 with hfiberIdx
  set xi_in := ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega
    (section16ComposedTreeBranch input geom) ξ).2.2 with hxi_in
  -- The node-determined recovered outgoing index.
  set i_rec := section16RecoverOuterIndex input geom tupleD a.1 outerLeaf with hi_rec
  set ξ_out := geom.readerOmega (geom.outerTuple tupleD)
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
      ((geom.outEdges (geom.outerTuple tupleD) a.1) i_rec).1) with hξ_out
  set i_out := section16ComposedFiberToIndex input geom tupleD a.1 ξ_out fiberIdx with hi_out
  -- The recovered index lands on the same outer leaf as the prefix (node-determinacy).
  have hnode_det : section16OuterLeafAtIndex input geom tupleD a.1 i_out = outerLeaf :=
    section16ComposedRecoveredIndex_outerLeaf_eq input geom tupleD a.1
      (Classical.arbitrary _) outerLeaf fiberIdx
  -- `leafEvalOf ξ h` unfolds to a `dite` on `h.1 < depth_out` over the recovered data.
  rw [section16ComposedLeafEvalOf]
  by_cases hlt : h.1 < input.numeric.outer.params.depth
  · -- prefix level: `bridge (pathEval i_out ξ_in ⟨h⟩)`; `hpath` + node-determinacy.
    rw [dite_eq_left hlt]
    congr 1
    rw [hpath i_out xi_in ⟨h.1, hlt⟩]
    congr 1
    rw [hnode_det]
  · -- final level: `finalEval i_out ξ_in`; `…_eq_bridge_finalEval` + `hleaf` + node-determinacy.
    rw [dite_eq_right hlt]
    -- `finalEval i_out ξ_in = bridge(leafPointEval i_out)` (using `hInner i_out`).
    rw [show section16ComposedFinalEval input geom tupleD a σ i_out xi_in =
        section16ComposedValueBridge input geom
          (section16ComposedLeafPointEval input geom tupleD a σ i_out) by
      rw [section16ComposedLeafPointEval_eq_bridge_finalEval input geom tupleD a σ i_out xi_in
        (hInner i_out), Equiv.apply_symm_apply]]
    congr 1
    rw [hleaf i_out]
    -- The final outer node at `⟨depth_out⟩`; node-determinacy + `h.1 = depth_out`.
    have hdepth : h.1 < (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).depth + 1 := h.2
    have hdeq : (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).depth
        = input.numeric.outer.params.depth :=
      input.outerTree.treeShape_depth_eq (geom.outerTuple tupleD) a.1
    have hh : h.1 = (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).depth := by
      rw [hdeq] at hdepth ⊢
      omega
    rw [hnode_det]
    simp only [hh]

/-- The depth-`h` OUTER node of a leaf's outer prefix is `section16ExtNodeToOuter` of the
depth-`h` EXTENDED node of the leaf.  Proof: decompose the leaf as `extendLeafInOmega
(restrict·).1 (restrict·).2` (`extendLeafInOmega_restrictLeafInOmega`) and apply
`section16ExtNodeToOuter_nodeAt`.  This factors the outer depth-`h` node through the
extended depth-`h` node, so two leaves sharing the extended node share the outer node. -/
theorem section16RestrictOuterLeaf_nodeAt (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (leaf : ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Leaf)
    (h : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).depth) :
    (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).nodeAt
        ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).restrictLeafInOmega
          (section16ComposedTreeBranch input geom) leaf).1
        ⟨h.1, h.2⟩ =
      section16ExtNodeToOuter input geom tupleD a_out
        (((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendOneLevelInOmega
            (section16ComposedTreeBranch input geom)).nodeAt leaf
          ⟨h.1, Nat.lt_succ_of_lt h.2⟩) := by
  classical
  -- Express `leaf = extendLeafInOmega (restrict leaf).1 (restrict leaf).2`, then convert.
  conv_rhs =>
    rw [← (input.outerTree.treeShape (geom.outerTuple tupleD) a_out).extendLeafInOmega_restrictLeafInOmega
        (section16ComposedTreeBranch input geom) leaf]
  rw [section16ExtNodeToOuter_nodeAt input geom tupleD a_out
    ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).restrictLeafInOmega
      (section16ComposedTreeBranch input geom) leaf).1
    ((input.outerTree.treeShape (geom.outerTuple tupleD) a_out).restrictLeafInOmega
      (section16ComposedTreeBranch input geom) leaf).2 h]

/-- **FORWARD agreement** (per leaf, per depth).  For the node-value table read off
canonical leaves, every leaf `ξ` agrees with the canonical leaf through `nodeAt ξ ⟨h⟩`.
By `section16ComposedLeafEvalOf_factors`, the composed leaf-eval at
depth `h` factors through the depth-`h` OUTER node of `ξ`'s outer prefix (node-determined
recovery via the label-fiber branch).  Since `ξ` and `canonicalLeaf (nodeAt ξ ⟨h⟩)` share
the extended node at depth `h`, their outer prefixes' depth-`h` nodes coincide
(`section16RestrictOuterLeaf_nodeAt` + `nodeAt_nodeCanonicalLeaf`), so both leaf-evals are
the SAME bridged outer node value. -/
theorem section16ComposedLeafEvalOf_nodeCanonical_agree (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin (section16ComposedAlgorithm input geom).tupleCount →
      Fin (section16ComposedAlgorithm input geom).tupleArity →
      (section16ComposedAlgorithm input geom).sourceDomain.Point)
    (a : ((section16ComposedAlgorithm input geom).instanceOf tupleD).evalGraph.graph.A)
    (σ : ((section16ComposedAlgorithm input geom).instanceOf tupleD).SigmaA.Decoded)
    (hInner : ∀ i_out : Fin input.numeric.outer.params.degLeft,
      section16InnerSatAt input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1) a.2
        (section16RestrictSigmaA input geom σ i_out))
    (nodeValOut : (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).Node →
      input.numeric.outer.targetDomain.Value)
    (hpath : ∀ (i_out : Fin input.numeric.outer.params.degLeft) (xi_in : geom.innerOmega)
        (h : Fin input.numeric.outer.params.depth),
      section16ComposedPathEval input geom tupleD a σ i_out xi_in h =
        nodeValOut ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).nodeAt
          (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
          ⟨h.1, by
            rw [input.outerTree.treeShape_depth_eq (geom.outerTuple tupleD) a.1]
            exact Nat.lt_succ_of_lt h.2⟩))
    (hleaf : ∀ i_out : Fin input.numeric.outer.params.degLeft,
      section16ComposedLeafPointEval input geom tupleD a σ i_out =
        nodeValOut ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).nodeAt
          (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
          ⟨(input.outerTree.treeShape (geom.outerTuple tupleD) a.1).depth,
            Nat.lt_succ_self _⟩))
    (ξ : ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Leaf)
    (h : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).depth) :
    section16ComposedLeafEvalOf input geom tupleD a σ ξ h =
      section16ComposedLeafEvalOf input geom tupleD a σ
        (section16ComposedNodeCanonicalLeaf input geom tupleD a
          (((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
            (section16ComposedTreeBranch input geom)).nodeAt ξ
            ⟨h.1, Nat.lt_succ_of_lt h.2⟩))
        ⟨h.1, h.2⟩ := by
  classical
  -- Both leaves factor through the depth-`h` outer node of their outer prefix
  -- (`…_factors`).  The depth-`h` outer node depends only on the depth-`h` extended node.
  rw [section16ComposedLeafEvalOf_factors input geom tupleD a σ hInner nodeValOut hpath hleaf ξ h,
    section16ComposedLeafEvalOf_factors input geom tupleD a σ hInner nodeValOut hpath hleaf
      (section16ComposedNodeCanonicalLeaf input geom tupleD a
        (((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
          (section16ComposedTreeBranch input geom)).nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩))
      ⟨h.1, h.2⟩]
  -- Both depth-`h` outer nodes are `ExtNodeToOuter` of the leaf's depth-`h` extended node
  -- (`section16RestrictOuterLeaf_nodeAt`).
  congr 2
  rw [section16RestrictOuterLeaf_nodeAt input geom tupleD a.1 ξ h,
    section16RestrictOuterLeaf_nodeAt input geom tupleD a.1
      (section16ComposedNodeCanonicalLeaf input geom tupleD a
        (((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
          (section16ComposedTreeBranch input geom)).nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩))
      ⟨h.1, h.2⟩]
  -- The extended depth-`h` nodes of `ξ` and `canonicalLeaf (nodeAt ξ ⟨h.1⟩)` coincide:
  -- the canonical leaf passes through `nodeAt ξ ⟨h.1⟩` (`nodeAt_nodeCanonicalLeaf`).
  congr 1
  exact (RegularTreeShape.nodeAt_nodeCanonicalLeaf
    ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
      (section16ComposedTreeBranch input geom))
    (((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
      (section16ComposedTreeBranch input geom)).nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩)).symm

/-- **FORWARD** (`section16ComposedSat → TreeConsistent`).  Given the inner-sat
conjunct and the outer node-value table of `section16ComposedSat`, the composed
extended tree's codeword table is tree-consistent.  The witnessing extended-node
assignment is, on prefix nodes, the bridged outer node value
(`section16ComposedValueBridge ∘ nodeValOut ∘ section16ExtNodeToOuter`), and on the
final node, the inner root value (read off any image leaf via the inner depth-1
consistency).  The prefix agreement uses conjunct (2) transported through
`section16ExtNodeToOuter_nodeAt`, and the final agreement uses conjunct (1)
through `section16InnerSatAt_treeConsistent_iff` + `TreeConsistent.nodeVal_spec`. -/
theorem section16ComposedSat_treeConsistent_forward (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin (section16ComposedAlgorithm input geom).tupleCount →
      Fin (section16ComposedAlgorithm input geom).tupleArity →
      (section16ComposedAlgorithm input geom).sourceDomain.Point)
    (a : ((section16ComposedAlgorithm input geom).instanceOf tupleD).evalGraph.graph.A)
    (σ : ((section16ComposedAlgorithm input geom).instanceOf tupleD).SigmaA.Decoded)
    (hInner : ∀ i_out : Fin input.numeric.outer.params.degLeft,
      section16InnerSatAt input geom tupleD
        ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
          ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1) a.2
        (section16RestrictSigmaA input geom σ i_out))
    (nodeValOut : (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).Node →
      input.numeric.outer.targetDomain.Value)
    (hpath : ∀ (i_out : Fin input.numeric.outer.params.degLeft) (xi_in : geom.innerOmega)
        (h : Fin input.numeric.outer.params.depth),
      section16ComposedPathEval input geom tupleD a σ i_out xi_in h =
        nodeValOut ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).nodeAt
          (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
          ⟨h.1, by
            rw [input.outerTree.treeShape_depth_eq (geom.outerTuple tupleD) a.1]
            exact Nat.lt_succ_of_lt h.2⟩))
    (hleaf : ∀ i_out : Fin input.numeric.outer.params.degLeft,
      section16ComposedLeafPointEval input geom tupleD a σ i_out =
        nodeValOut ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).nodeAt
          (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
          ⟨(input.outerTree.treeShape (geom.outerTuple tupleD) a.1).depth,
            Nat.lt_succ_self _⟩)) :
    TreeConsistent
      ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom))
      (section16ComposedLeafEvalOf input geom tupleD a σ) := by
  classical
  -- The witnessing extended-node assignment: on a prefix node (depth `< depth_out`)
  -- the bridged outer node value (`hpath` transported through
  -- `section16ExtNodeToOuter_nodeAt`); on the depth-`depth_out` final node any inner
  -- root value (the inner-sat constancy `section16ComposedFinalEval_const_of_innerSat`
  -- makes the final level agree).  We build the table by reading off a canonical leaf
  -- through each node and prove agreement leaf-by-leaf.
  refine treeConsistent_of_nodeVal (fun node => ?_) ?_
  · -- The node value: read the composed leaf-eval at the canonical leaf whose path
    -- passes through `node`, at the node's own depth (guarded: the `TreeConsistent`
    -- range only feeds nodes at depths `< extended.depth`; the final full-leaf level
    -- is never used, so a `Classical.arbitrary` fallback there is harmless).
    refine
      if hlt : node.1.1 <
          ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
            (section16ComposedTreeBranch input geom)).depth then
        section16ComposedLeafEvalOf input geom tupleD a σ
          (section16ComposedNodeCanonicalLeaf input geom tupleD a node)
          ⟨node.1.1, hlt⟩
      else
        -- Never reached by the `TreeConsistent` range; fall back to the depth-0 entry
        -- (the extended tree has depth `depth_out + 1 ≥ 1`, so `0` is a valid level).
        section16ComposedLeafEvalOf input geom tupleD a σ
          (section16ComposedNodeCanonicalLeaf input geom tupleD a node)
          ⟨0, Nat.succ_pos _⟩
  · -- Agreement: every leaf `ξ` agrees with the canonical leaf through `nodeAt ξ h`.
    intro ξ h
    show section16ComposedLeafEvalOf input geom tupleD a σ ξ h =
      if hlt : h.1 <
          ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
            (section16ComposedTreeBranch input geom)).depth then
        section16ComposedLeafEvalOf input geom tupleD a σ
          (section16ComposedNodeCanonicalLeaf input geom tupleD a
            (((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
              (section16ComposedTreeBranch input geom)).nodeAt ξ
              ⟨h.1, Nat.lt_succ_of_lt h.2⟩))
          ⟨h.1, hlt⟩
      else _
    rw [dite_eq_left h.2]
    exact section16ComposedLeafEvalOf_nodeCanonical_agree input geom tupleD a σ
      hInner nodeValOut hpath hleaf ξ h

/-- **BACKWARD conjunct (2a) — the prefix (`hpath`) row.**  From the extended
tree-consistency witness `nodeValExt`, the outer node-value table
`bridge.symm ∘ nodeValExt ∘ section16OuterNodeToExt` reproduces every composed path
evaluation.  The image leaf
`section16ComposedOmegaToLeaf ⟨i_out, ξ_in⟩` recovers `bridge(pathEval i_out ξ_in h)` as
its prefix entry (`section16ComposedLeafEvalOf_omegaToLeaf_prefix`), `hagreeExt` pins it
to `nodeValExt` at the extended node, and the section identity
`section16OuterNodeToExt_nodeAt` identifies that extended node with the
embedding of the outer node, so `bridge.symm` cancels the bridge. -/
theorem section16ComposedSat_conjunct2_hpath_of_treeConsistent
    (input : Section16CompositionInput) (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (σ : (section16ComposedSigmaA input geom).Decoded)
    (nodeValExt : ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Node →
      input.numeric.inner.targetDomain.Value)
    (hagreeExt : ∀ (ξ : ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Leaf)
        (h : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
          (section16ComposedTreeBranch input geom)).depth),
      section16ComposedLeafEvalOf input geom tupleD a σ ξ h =
        nodeValExt (((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
          (section16ComposedTreeBranch input geom)).nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩)) :
    ∀ (i_out : Fin input.numeric.outer.params.degLeft) (xi_in : geom.innerOmega)
        (h : Fin input.numeric.outer.params.depth),
      section16ComposedPathEval input geom tupleD a σ i_out xi_in h =
        (section16ComposedValueBridge input geom).symm
          (nodeValExt (section16OuterNodeToExt input geom tupleD a.1
            ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).nodeAt
              (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
              ⟨h.1, by
                rw [input.outerTree.treeShape_depth_eq (geom.outerTuple tupleD) a.1]
                exact Nat.lt_succ_of_lt h.2⟩))) := by
  classical
  intro i_out xi_in h
  -- The extended depth index for `h` (level `h.1 < depth_out < depth_out + 1`).
  set hext : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
      (section16ComposedTreeBranch input geom)).depth :=
    ⟨h.1, by
      rw [RegularTreeShape.extendOneLevelInOmega_depth,
        input.outerTree.treeShape_depth_eq (geom.outerTuple tupleD) a.1]
      exact Nat.lt_succ_of_lt h.2⟩ with hhext
  have hlt : hext.1 < input.numeric.outer.params.depth := h.2
  have hag := hagreeExt (section16ComposedOmegaToLeaf input geom tupleD a ⟨i_out, xi_in⟩) hext
  rw [section16ComposedLeafEvalOf_omegaToLeaf_prefix input geom tupleD a σ i_out xi_in hext hlt]
    at hag
  -- The extended node on the image leaf path identifies with `section16OuterNodeToExt`.
  -- The image leaf is `extendLeafInOmega (outerLeafAtIndex i_out) ⟨indexToFiber i_out, ξ_in⟩`.
  rw [show (section16ComposedOmegaToLeaf input geom tupleD a ⟨i_out, xi_in⟩) =
      (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendLeafInOmega
        (section16ComposedTreeBranch input geom)
        (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
        ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩ from rfl] at hag
  rw [← section16OuterNodeToExt_nodeAt input geom tupleD a.1
      (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
      ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩ hext] at hag
  -- Cancel the bridge: `pathEval = bridge.symm (nodeValExt (extNode))`.
  have := congrArg (section16ComposedValueBridge input geom).symm hag
  rw [Equiv.symm_apply_apply] at this
  simpa only [hhext] using this

/-- **The extended `nodeValExt` at the FINAL outer node is the inner
final-eval.**  The image leaf `section16ComposedOmegaToLeaf ⟨i_out, ξ_in⟩` has outer
prefix `section16OuterLeafAtIndex i_out`; its extended `nodeAt` at the final depth
`depth_out` (`section16OuterNodeToExt_nodeAt`) is the embedding of the outer node
`nodeAt (outerLeafAtIndex i_out) ⟨depth_out⟩`, and its composed leaf-eval there is the
inner final-eval (`section16ComposedLeafEvalOf_omegaToLeaf_final`).  So `hagreeExt` at
that leaf pins `nodeValExt (outerNodeToExt finalNode) = section16ComposedFinalEval`. -/
theorem section16ComposedFinalEval_eq_nodeValExt_final (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A ×
      geom.innerA)
    (σ : (section16ComposedSigmaA input geom).Decoded)
    (i_out : Fin input.numeric.outer.params.degLeft)
    (xi_in : geom.innerOmega)
    (nodeValExt : ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Node →
      input.numeric.inner.targetDomain.Value)
    (hagreeExt : ∀ (ξ : ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom)).Leaf)
        (h : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
          (section16ComposedTreeBranch input geom)).depth),
      section16ComposedLeafEvalOf input geom tupleD a σ ξ h =
        nodeValExt (((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
          (section16ComposedTreeBranch input geom)).nodeAt ξ ⟨h.1, Nat.lt_succ_of_lt h.2⟩)) :
    section16ComposedFinalEval input geom tupleD a σ i_out xi_in =
      nodeValExt (section16OuterNodeToExt input geom tupleD a.1
        ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).nodeAt
          (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
          ⟨(input.outerTree.treeShape (geom.outerTuple tupleD) a.1).depth,
            Nat.lt_succ_self _⟩)) := by
  classical
  -- The final extended depth index `⟨depth_out, …⟩ : Fin (depth_out + 1)`, viewed in
  -- the extended tree (`Fin (depth_out + 1 + 1)`).
  set hfin : Fin ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
      (section16ComposedTreeBranch input geom)).depth :=
    ⟨(input.outerTree.treeShape (geom.outerTuple tupleD) a.1).depth, by
      rw [RegularTreeShape.extendOneLevelInOmega_depth]; exact Nat.lt_succ_self _⟩ with hhfin
  -- `hfin.1 = depth_out` is not `< depth_out`, so the composed leaf-eval at the image
  -- leaf is the inner final-eval.
  have hfin_val : hfin.1 = input.numeric.outer.params.depth := by
    rw [hhfin]
    exact input.outerTree.treeShape_depth_eq (geom.outerTuple tupleD) a.1
  have hge : ¬ hfin.1 < input.numeric.outer.params.depth := by
    rw [hfin_val]; exact Nat.lt_irrefl _
  have himg := section16ComposedLeafEvalOf_omegaToLeaf_final input geom tupleD a σ i_out xi_in
    hfin hge
  have hag := hagreeExt (section16ComposedOmegaToLeaf input geom tupleD a ⟨i_out, xi_in⟩) hfin
  rw [himg] at hag
  -- The extended node on the image leaf at depth `hfin` is the embedding of the outer
  -- final node (via `section16OuterNodeToExt_nodeAt`).
  rw [show (section16ComposedOmegaToLeaf input geom tupleD a ⟨i_out, xi_in⟩) =
      (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendLeafInOmega
        (section16ComposedTreeBranch input geom)
        (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
        ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩ from rfl] at hag
  rw [← section16OuterNodeToExt_nodeAt input geom tupleD a.1
      (section16OuterLeafAtIndex input geom tupleD a.1 i_out)
      ⟨section16ComposedIndexToFiber input geom tupleD a.1 i_out, xi_in⟩
      ⟨hfin.1, hfin.2⟩] at hag
  simpa only [hhfin] using hag

/-- **BACKWARD** (`TreeConsistent → section16ComposedSat`).  From a tree-consistent
extended table extract: (1) the inner-sat conjunct — the final `ξ_in`-branched level
gives inner-value tree-consistency per `i_out` (via `section16InnerSatAt_treeConsistent_iff`
+ `treeConsistent_of_depth_one_all_agree`); and (2) the outer node-value table —
restrict the extended `nodeVal` to prefix nodes and transport through
`section16ExtNodeToOuter_nodeAt`. -/
theorem section16ComposedSat_treeConsistent_backward (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin (section16ComposedAlgorithm input geom).tupleCount →
      Fin (section16ComposedAlgorithm input geom).tupleArity →
      (section16ComposedAlgorithm input geom).sourceDomain.Point)
    (a : ((section16ComposedAlgorithm input geom).instanceOf tupleD).evalGraph.graph.A)
    (σ : ((section16ComposedAlgorithm input geom).instanceOf tupleD).SigmaA.Decoded)
    (hTC : TreeConsistent
      ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom))
      (section16ComposedLeafEvalOf input geom tupleD a σ)) :
    section16ComposedSat input geom tupleD a σ := by
  classical
  refine ⟨?_, ?_⟩
  · -- Conjunct (1): inner sat for every outgoing index.
    exact section16ComposedSat_innerSat_of_treeConsistent input geom tupleD a σ hTC
  · -- Conjunct (2): the outer node-value table.  The witness is the extended
    -- tree-consistency node value `hTC.nodeVal` transported back to the outer value
    -- carrier via `bridge.symm`, read at the extended node on the image leaf's path.
    -- The prefix row (`hpath`) follows from `hTC.nodeVal_spec` at the image leaf via
    -- `section16ComposedLeafEvalOf_omegaToLeaf_prefix` + `bridge.symm_apply_apply`.  The
    -- final leaf row (`hleaf`) constrains the outer point-eval
    -- `section16ComposedLeafPointEval`, while the final level records the inner
    -- value table `section16ComposedFinalEval`, so `hTC` pins only the latter; the
    -- point-evaluation bridge links the two.
    -- The inner-sat conjunct (1), needed for the final row's point-eval bridge.
    have hInnerAll := section16ComposedSat_innerSat_of_treeConsistent input geom tupleD a σ hTC
    obtain ⟨nodeValExt, hagreeExt⟩ := hTC
    refine ⟨fun n_out =>
      (section16ComposedValueBridge input geom).symm
        (nodeValExt (section16OuterNodeToExt input geom tupleD a.1 n_out)), ?_, ?_⟩
    · -- prefix row (`hpath`): via the image-leaf prefix lemma + `nodeValExt` spec.
      exact section16ComposedSat_conjunct2_hpath_of_treeConsistent input geom tupleD a σ
        nodeValExt hagreeExt
    · -- final row (`hleaf`): pick any inner branch `ξ_in`
      -- (`geom.innerOmega` is nonempty); the outer point-eval equals
      -- `bridge.symm (finalEval i_out ξ_in)` (`…_eq_bridge_finalEval`, using the
      -- Def-7.6(1) root-opinion field), and `nodeValExt` at the final outer node is that
      -- same `finalEval` (`…_eq_nodeValExt_final`, from `hagreeExt`).  So the outer
      -- point-eval and the inner value table are linked through the inner reader's
      -- point-root consistency law.
      intro i_out
      obtain ⟨xi_in⟩ := (inferInstance : Nonempty geom.innerOmega)
      rw [section16ComposedLeafPointEval_eq_bridge_finalEval input geom tupleD a σ i_out xi_in
        (hInnerAll i_out)]
      exact congrArg (section16ComposedValueBridge input geom).symm
        (section16ComposedFinalEval_eq_nodeValExt_final input geom tupleD a σ i_out xi_in
          nodeValExt hagreeExt)

/-- **Def 7.5(1) satisfaction law** for the composed reader: the composed graph's
`sat` predicate (`section16ComposedSat`) is exactly tree-consistency of the
composed codeword-evaluation table over the extended outer tree. -/
theorem section16ComposedSat_treeSat_iff (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin (section16ComposedAlgorithm input geom).tupleCount →
      Fin (section16ComposedAlgorithm input geom).tupleArity →
      (section16ComposedAlgorithm input geom).sourceDomain.Point)
    (a : ((section16ComposedAlgorithm input geom).instanceOf tupleD).evalGraph.graph.A)
    (σ : ((section16ComposedAlgorithm input geom).instanceOf tupleD).SigmaA.Decoded) :
    ((section16ComposedAlgorithm input geom).instanceOf tupleD).evalGraph.graph.sat a σ ↔
      TreeConsistent
        ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
           (section16ComposedTreeBranch input geom))
        (section16ComposedLeafEvalOf input geom tupleD a σ) := by
  -- `section16ComposedSat` (the composed graph's `sat`, so the `show` below is `rfl`) is a
  -- conjunction:
  --   (1) `∀ i_out, section16InnerSatAt b_out a.2 (restrict σ i_out)` — the abstract inner sat;
  --   (2) `∃ nodeVal_out, (outer path/leaf evals are consistent over the outer tree)`.
  -- Conjunct (1) is converted to and from inner value tree-consistency by
  -- `section16InnerSatAt_treeConsistent_iff`, using the inner RM-RPR's own Def-7.5(1) law
  -- (`input.innerTree`, paper Def 7.6(1) → 7.5(1)).  The inner tree has depth 1
  -- (`RMRPRConstructionAlgorithm.depth_eq_one`), so "all leaves agree on the root" is a
  -- single inner field value; this is the paper's value-consistency satisfaction, not
  -- decoded equality.  The final level of `section16ComposedLeafEvalOf` records the inner
  -- value table `section16ComposedFinalEval` branched by `ξ_in`, and the prefix records
  -- `section16ComposedPathEval`.  The two directions are
  -- `section16ComposedSat_treeConsistent_forward` and `_backward`.
  show section16ComposedSat input geom tupleD a σ ↔
    TreeConsistent
      ((input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
        (section16ComposedTreeBranch input geom))
      (section16ComposedLeafEvalOf input geom tupleD a σ)
  constructor
  · -- forward: `section16ComposedSat` → `TreeConsistent` (extended tree).
    rintro ⟨hInner, nodeValOut, hpath, hleaf⟩
    exact section16ComposedSat_treeConsistent_forward input geom tupleD a σ
      hInner nodeValOut hpath hleaf
  · -- backward: `TreeConsistent` (extended tree) → `section16ComposedSat`.
    intro hTC
    exact section16ComposedSat_treeConsistent_backward input geom tupleD a σ hTC

/-- **Def 7.5(3) projection law** for the composed reader: the composed graph's
`proj a σ ξ` agrees with the leaf projection at the same left vertex `a`.
Both sides are `innerProj a.2 (restrict σ ξ.1) ξ.2`, so the equality is definitional.
The projection retains its dependence on the inner vertex `a.2`. -/
theorem section16ComposedProj_eq_leaf (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin (section16ComposedAlgorithm input geom).tupleCount →
      Fin (section16ComposedAlgorithm input geom).tupleArity →
      (section16ComposedAlgorithm input geom).sourceDomain.Point)
    (a : ((section16ComposedAlgorithm input geom).instanceOf tupleD).evalGraph.graph.A)
    (σ : ((section16ComposedAlgorithm input geom).instanceOf tupleD).SigmaA.Decoded)
    (ξ : ((section16ComposedAlgorithm input geom).instanceOf tupleD).evalGraph.graph.Omega) :
    ((section16ComposedAlgorithm input geom).instanceOf tupleD).evalGraph.graph.proj a σ ξ =
      section16ComposedLeafProj input geom tupleD a σ ξ := by
  -- Since `RMRRTreeReaderData.leafProj`/`.proj_eq_leaf` carry the left vertex `a`, the
  -- composed `proj` (`section16ComposedGraph`) is definitionally
  -- `geom.innerProj a.2 (section16RestrictSigmaA … σ ξ.1) ξ.2`, which is
  -- `section16ComposedLeafProj input geom tupleD a σ ξ`.  Paper Def 7.6
  -- `evalp(a, σ_a) = σ_a(ξ₀)(P_{a,ξ₀}(0))` depends on `a`; with the `a`-binder both sides
  -- use the same inner vertex `a.2`, so the law holds by `rfl`.
  rfl

/-- The §16 composed Def-7.5 tree-reader data (paper step 8): the composed
satisfiability tree is the outer tree extended by one final level branched over the label
fiber `section16ComposedTreeBranch = Fin outLabelMultiplicity × Ω_in`, whose final-level
values are the inner evaluations `section16ComposedFinalEval`.  This exposes the composed
RM-RR's tree-reader data so a further composition (§9.5) can use it as its outer tree. -/
noncomputable def section16ComposedTreeReader (input : Section16CompositionInput)
    (geom : Section16Geometry input) :
    RMRRTreeReaderData (section16ComposedAlgorithm input geom) where
  Omega := section16ComposedReaderOmega input geom
  omegaFintype := by
    dsimp [section16ComposedReaderOmega]
    letI := geom.innerOmegaFintype
    infer_instance
  omegaDecEq := by
    dsimp [section16ComposedReaderOmega]
    letI := geom.innerOmegaFintype
    letI := geom.innerUniform.decEqOmega
    infer_instance
  omega_card_le_degLeft := by
    let : Fintype input.numeric.inner.uniform.Omega := input.numeric.inner.uniform.fintypeOmega
    change Fintype.card
        (Fin input.numeric.outer.params.degLeft × input.numeric.inner.uniform.Omega) ≤
      input.numeric.outer.params.degLeft * input.numeric.inner.params.degLeft
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left input.numeric.outer.params.degLeft
      (RMRPRConstructionAlgorithm.uniformOmega_card_le_degLeft input.numeric.inner)
  readerOmega := fun tupleD ξ => section16ComposedReaderLabel input geom tupleD ξ
  readerOmega_injective := fun _tupleD _ _ h => h
  outEdges := fun tupleD a =>
    (Fintype.equivFinOfCardEq
      ((section16ComposedAlgorithm input geom).output_leftDegree_eq tupleD a)).symm
  -- The outer factor is `1` (the composed outgoing index pins the
  -- outer edge exactly, `section16_outerEdgeIndexFiber_card`), so the composed
  -- per-label multiplicity equals the inner constant `section16InnerLabelMultiplicity`
  -- (the inner RM-RPR's `labelFiberMultiplicity`), not the product
  -- `outerTree.outLabelMultiplicity * inner.degLeft`.
  outLabelMultiplicity := section16InnerLabelMultiplicity input geom
  outLabelFiber_card := by
    intro tupleD a ξ
    -- `section16ComposedReaderLabel` is the identity on `Ω = [degleft_out] × Ω_in`,
    -- so the reader fiber is the composed `label = ξ` fiber.  Reduce it to the inner
    -- per-label fiber over the unique outer edge (`section16_composedLabelFiber_card`),
    -- then conclude with the inner regularity `section16InnerLabelFiberCard_eq`.
    have hcomp := section16_composedLabelFiber_card input geom tupleD a ξ
    rw [section16InnerLabelFiberCard_eq input geom tupleD
        ((geom.outEdges (geom.outerTuple tupleD) a.1) ξ.1).1 a.2 ξ.2] at hcomp
    rw [← hcomp]
    convert rfl using 1
    congr 1
    exact Subsingleton.elim _ _
  -- The composed `outLabelMultiplicity = section16InnerLabelMultiplicity =
  -- inner.labelFiberMultiplicity`, positive by the inner RM-RPR's
  -- `labelFiberMultiplicity_pos`.
  outLabelMultiplicity_pos := input.numeric.inner.labelFiberMultiplicity_pos
  treeShape := fun tupleD a =>
    (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendOneLevelInOmega
      (section16ComposedTreeBranch input geom)
  omegaToLeaf := fun tupleD a ξ => section16ComposedOmegaToLeaf input geom tupleD a ξ
  omegaToLeaf_injective := fun tupleD a =>
    section16ComposedOmegaToLeaf_injective input geom tupleD a
  treeShape_depth_eq := fun tupleD a => by
    dsimp [section16ComposedAlgorithm, section16ComposedParams]
    rw [input.outerTree.treeShape_depth_eq (geom.outerTuple tupleD) a.1]
  pointSpec := fun tupleD a ξ h =>
    section16ComposedPointSpec input geom tupleD a ξ h
  valueEquiv := geom.targetValueEquiv
  targetEvalPoints := fun tupleD b q =>
    section16ComposedTargetEvalPoints input geom tupleD b q
  eval_targetEvalPoints := fun tupleD b σ q =>
    section16ComposedEval_targetEvalPoints input geom tupleD b σ q
  leafEvalOf := fun tupleD a sigmaA leaf h =>
    section16ComposedLeafEvalOf input geom tupleD a sigmaA leaf h
  sat_treeSat_iff := fun tupleD a sigmaA =>
    section16ComposedSat_treeSat_iff input geom tupleD a sigmaA
  leafProj := fun tupleD a sigmaA ξ =>
    section16ComposedLeafProj input geom tupleD a sigmaA ξ
  proj_eq_leaf := fun tupleD a sigmaA ξ =>
    section16ComposedProj_eq_leaf input geom tupleD a sigmaA ξ

/-- **The composed reader's Def-7.5(1) graph-label codeword-evaluation
law** (`RMRRTreeReaderGraphLabelEvalLaw` on `section16ComposedTreeReader`).

For every composed graph label `ξ = ⟨i_out, ξ_in⟩`, evaluating the composed projection
`proj a σ ξ = m := innerProj a.2 (restrict σ i_out) ξ_in` at the ancestor point
`P_{a,ξ}(h)` agrees with the composed `leafEvalOf` table at depth `h`:

* **prefix (`h < depth_out`)**: by `section16ComposedPointSpec_omegaToLeaf_prefix` +
  `section16ComposedLeafEvalOf_omegaToLeaf_prefix` + `section16ComposedPrefixValue_collapse`;
* **final (`h = depth_out`)**: by `section16ComposedPointSpec_omegaToLeaf_final` +
  `section16ComposedLeafEvalOf_omegaToLeaf_final`, then the inner graph-label law
  `hInner : RMRPRTreeReaderGraphLabelEvalLaw` (for the §9.2 inner reader this is
  `lemma92InnerTreeReader_for_graphLabelEvalLaw`), via `innerProj_uniform` matching
  `m = inner.graph.proj a_in σ_in ξ_in`.

`hInner` is the inner reader's Def-7.5(1) law, taken as a hypothesis (the outer analogue is
`lemma91OuterTreeReader`). -/
theorem section16ComposedTreeReader_graphLabelEvalLaw (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (hInner : RMRPRTreeReaderGraphLabelEvalLaw input.numeric.inner input.innerTree) :
    RMRRTreeReaderGraphLabelEvalLaw (section16ComposedAlgorithm input geom)
      (section16ComposedTreeReader input geom) := by
  classical
  intro tupleD a σ ξ h
  -- The composed reader's `readerOmega` is the identity, so the queried leaf is the image
  -- leaf at `ξ = ⟨ξ.1, ξ.2⟩`.  Reduce `proj` to the composed leaf projection `m`.
  rw [section16ComposedProj_eq_leaf input geom tupleD a σ ξ]
  show (section16ComposedLeafProj input geom tupleD a σ (ξ.1, ξ.2)).1
        (section16ComposedPointSpec input geom tupleD a
          (section16ComposedOmegaToLeaf input geom tupleD a (ξ.1, ξ.2)) h) =
      section16ComposedLeafEvalOf input geom tupleD a σ
        (section16ComposedOmegaToLeaf input geom tupleD a (ξ.1, ξ.2)) _
  by_cases hlt : h.1 < input.numeric.outer.params.depth
  · -- prefix level
    rw [section16ComposedPointSpec_omegaToLeaf_prefix input geom tupleD a ξ.1 ξ.2 h hlt]
    refine Eq.trans ?_
      (section16ComposedLeafEvalOf_omegaToLeaf_prefix input geom tupleD a σ ξ.1 ξ.2 _ hlt).symm
    unfold section16ComposedPathEval section16ComposedLeafProj
    -- Both sides now read `m = geom.innerProj a.2 (restrict σ ξ.1) ξ.2` at the same inner
    -- edge-path slot, so the prefix-value collapse lemma identifies them.
    refine (section16ComposedPrefixValue_collapse input geom _
        (geom.innerProj a.2 (section16RestrictSigmaA input geom σ ξ.1) ξ.2) _ _).symm.trans ?_
    congr 4
  · -- final level
    rw [section16ComposedPointSpec_omegaToLeaf_final input geom tupleD a ξ.1 ξ.2 h hlt]
    refine Eq.trans ?_
      (section16ComposedLeafEvalOf_omegaToLeaf_final input geom tupleD a σ ξ.1 ξ.2 _ hlt).symm
    set b_out := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
      ((geom.outEdges (geom.outerTuple tupleD) a.1) ξ.1).1 with hb_out
    set tupleIn := section16QueriedPoints input geom tupleD b_out with htupleIn
    set a_in := (geom.innerAEquiv tupleIn).symm a.2 with ha_in
    set σ_in := section16InnerSigmaAAt input geom tupleD b_out
      (section16RestrictSigmaA input geom σ ξ.1) with hσ_in
    set ξ_in_raw := (geom.innerLabelEquiv tupleIn).symm ξ.2 with hξ_in_raw
    -- `section16ComposedFinalEval = innerTree.leafEvalOf tupleIn a_in σ_in (innerLeaf) ⟨0⟩`.
    show (section16ComposedLeafProj input geom tupleD a σ (ξ.1, ξ.2)).1
        (input.innerTree.pointSpec tupleIn a_in
          (section16ComposedInnerLeafAt input geom tupleD b_out a.2 ξ.2)
          ⟨0, by rw [input.numeric.inner.depth_eq_one]; exact Nat.one_pos⟩) =
      section16InnerLeafEvalAt input geom tupleD b_out a.2
        (section16RestrictSigmaA input geom σ ξ.1)
        (section16ComposedInnerLeafAt input geom tupleD b_out a.2 ξ.2)
        ⟨0, section16InnerTreeShapeAt_depth_pos input geom tupleD b_out a.2⟩
    unfold section16InnerLeafEvalAt section16ComposedInnerLeafAt
    -- The inner graph-label law at `(a_in, σ_in, ξ_in_raw, ⟨0⟩)`.
    have hlaw := hInner tupleIn a_in σ_in ξ_in_raw
      ⟨0, by rw [input.numeric.inner.depth_eq_one]; exact Nat.one_pos⟩
    -- `inner.graph.proj a_in σ_in ξ_in_raw = section16ComposedLeafProj a σ ξ` (innerProj_uniform).
    have hproj : (input.numeric.inner.instanceOf tupleIn).evalGraph.base.graph.proj
          a_in σ_in ξ_in_raw =
        section16ComposedLeafProj input geom tupleD a σ (ξ.1, ξ.2) := by
      rw [geom.innerProj_uniform tupleIn a_in σ_in ξ_in_raw]
      unfold section16ComposedLeafProj
      rw [ha_in, Equiv.apply_symm_apply, hξ_in_raw, Equiv.apply_symm_apply]
      rw [hσ_in]
      unfold section16InnerSigmaAAt
      rw [Equiv.apply_symm_apply]
    rw [hproj] at hlaw
    exact hlaw

/-- **The composed reader's Def-7.5(3) leaf-projection surjectivity**
(`RMRRTreeReaderLeafProjSurjective` on `section16ComposedTreeReader`).

For every target per-label assignment `g : Ω → inner.targetDomain.Decoded` (with `Ω =
[degleft]×Ω_in`), there is a composed left message `σ` whose composed leaf projection realizes
`g`.  Built slot-by-slot: for each outgoing index `i_out`, the inner law
`hInner : RMRPRTreeReaderLeafProjSurjective` (for the §9.2 inner reader this is
`lemma92InnerTreeReader_for_leafProjSurj`) realizes `g(i_out, ·)` by an inner left message
`σ'_{i_out}`; `innerProj_uniform` transports it to a uniform `innerSigmaA.Decoded` slot, and the
composed `σ` is their function-space assembly. -/
theorem section16ComposedTreeReader_leafProjSurjective (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (hInner : RMRPRTreeReaderLeafProjSurjective input.numeric.inner input.innerTree) :
    RMRRTreeReaderLeafProjSurjective (section16ComposedAlgorithm input geom)
      (section16ComposedTreeReader input geom) := by
  classical
  intro tupleD a g
  -- For each outgoing index `i_out`, the inner law gives a uniform-`innerSigmaA` slot whose
  -- uniform projection `geom.innerProj a.2 sᵢ ξ_in` realizes `g (i_out, ξ_in)`.
  have hslot : ∀ i_out : Fin input.numeric.outer.params.degLeft,
      ∃ s : geom.innerSigmaA.Decoded, ∀ ξ_in : geom.innerOmega,
        geom.innerProj a.2 s ξ_in = g (i_out, ξ_in) := by
    intro i_out
    set b_out := (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.right
      ((geom.outEdges (geom.outerTuple tupleD) a.1) i_out).1 with hb_out
    set tupleIn := section16QueriedPoints input geom tupleD b_out with htupleIn
    set a_in := (geom.innerAEquiv tupleIn).symm a.2 with ha_in
    -- The inner per-label target assignment `g'` (translate `Ω_in` via `innerLabelEquiv`).
    obtain ⟨σ', hσ'⟩ := hInner tupleIn a_in
      (fun ξ' => g (i_out, geom.innerLabelEquiv tupleIn ξ'))
    refine ⟨geom.innerSigmaAEquiv tupleIn σ', fun ξ_in => ?_⟩
    have h1 := hσ' ((geom.innerLabelEquiv tupleIn).symm ξ_in)
    -- `innerTree.leafProj = inner.graph.proj` (proj_eq_leaf), then `innerProj_uniform`.
    rw [← input.innerTree.proj_eq_leaf tupleIn a_in σ'
      ((geom.innerLabelEquiv tupleIn).symm ξ_in)] at h1
    rw [geom.innerProj_uniform tupleIn a_in σ'
      ((geom.innerLabelEquiv tupleIn).symm ξ_in)] at h1
    rw [ha_in, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    exact h1
  -- Choose a slot message per `i_out` and assemble the composed function-space message.
  choose s hs using hslot
  refine ⟨⟨fun p => (s p.1).1 p.2, fun i => (s i).2⟩, fun ξ => ?_⟩
  -- The composed leaf projection at `ξ = ⟨ξ.1, ξ.2⟩` is `geom.innerProj a.2 (restrict σ ξ.1) ξ.2`,
  -- and `restrict σ ξ.1 = s ξ.1` (function-space restriction round-trip), realizing `g ξ`.
  show section16ComposedLeafProj input geom tupleD a
      ⟨fun p => (s p.1).1 p.2, fun i => (s i).2⟩ ξ = g ξ
  unfold section16ComposedLeafProj
  have hrestrict : section16RestrictSigmaA input geom
      ⟨fun p => (s p.1).1 p.2, fun i => (s i).2⟩ ξ.1 = s ξ.1 := by
    rfl
  rw [hrestrict]
  exact hs ξ.1 ξ.2

/-- **Fiber round-trip on the FIBER-INDEX.**  `indexToFiber (fiberToIndex
ξ_out f) = f`: the position of `fiberToIndex ξ_out f` within its own label fiber is `f`.  The
recovered index's own label IS `ξ_out` (`section16ComposedFiberToIndex_label`), so
`indexToFiber` re-keys by `ξ_out`, and the fiber bijection's `symm_apply_apply` returns `f`. -/
theorem section16ComposedIndexToFiber_fiberToIndex_eq (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (tupleD : Fin input.numeric.outer.tupleCount → Fin input.numeric.outer.tupleArity →
      input.numeric.outer.sourceDomain.Point)
    (a_out : (input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.A)
    (ξ_out : input.outerTree.Omega) (f : Fin geom.outLabelMultiplicity) :
    section16ComposedIndexToFiber input geom tupleD a_out
        (section16ComposedFiberToIndex input geom tupleD a_out ξ_out f)
      = f := by
  classical
  -- `fiberToIndex ξ_out` is injective (composite of the `fiberBij ξ_out` Equiv, `.1` to a
  -- subtype, and the `outEdges`-inverse `outerEdgeIndex`), so it suffices to show
  -- `fiberToIndex ξ_out (indexToFiber (fiberToIndex ξ_out f)) = fiberToIndex ξ_out f`.
  have hinj : Function.Injective
      (section16ComposedFiberToIndex input geom tupleD a_out ξ_out) := by
    intro f₁ f₂ heq
    have h1 := section16ComposedFiberToIndex_recovers_edge input geom tupleD a_out
      ((section16ComposedFiberBij input geom tupleD a_out ξ_out f₁).1).1
      ((section16ComposedFiberBij input geom tupleD a_out ξ_out f₁).1).2
    have h2 := section16ComposedFiberToIndex_recovers_edge input geom tupleD a_out
      ((section16ComposedFiberBij input geom tupleD a_out ξ_out f₂).1).1
      ((section16ComposedFiberBij input geom tupleD a_out ξ_out f₂).1).2
    -- `outEdges (fiberToIndex ξ_out fᵢ) = (fiberBij ξ_out fᵢ).1`; with `heq` the LHS agree.
    have hedge : ((section16ComposedFiberBij input geom tupleD a_out ξ_out f₁).1).1 =
        ((section16ComposedFiberBij input geom tupleD a_out ξ_out f₂).1).1 := by
      rw [← h1, ← h2]
      exact congrArg (fun i => ((geom.outEdges (geom.outerTuple tupleD) a_out) i).1) heq
    -- `fiberBij ξ_out` is an Equiv: injective.
    apply (section16ComposedFiberBij input geom tupleD a_out ξ_out).injective
    apply Subtype.ext
    apply Subtype.ext
    exact hedge
  apply hinj
  -- The round-trip `fiberToIndex (label(outEdges i)) (indexToFiber i) = i` at
  -- `i := fiberToIndex ξ_out f`, with `label(outEdges i) = ξ_out` (fiberToIndex_label).
  have hkey := section16ComposedFiberToIndex_indexToFiber_eq input geom tupleD a_out
    (section16ComposedFiberToIndex input geom tupleD a_out ξ_out f)
  rw [section16ComposedFiberToIndex_label input geom tupleD a_out ξ_out f] at hkey
  exact hkey

/-- **The composed reader's Def-7.5(1) leaf-set surjectivity**
(`RMRRTreeReaderOmegaToLeafSurj` on `section16ComposedTreeReader`).

Every composed satisfiability-tree leaf is `omegaToLeaf (readerOmega ω)` for some composed
graph label `ω`.  `readerOmega` is the identity, so it suffices that `section16ComposedOmegaToLeaf`
is surjective: any extended leaf `L` restricts to `(outerLeaf, fiberIdx, ξ_in)`; the index
`i_out := fiberToIndex (label(recover outerLeaf)) fiberIdx` satisfies both `outerLeafAtIndex i_out
= outerLeaf` (`section16ComposedRecoveredIndex_outerLeaf_eq`) and `indexToFiber i_out = fiberIdx`
(`section16ComposedIndexToFiber_fiberToIndex_eq`), so `omegaToLeaf ⟨i_out, ξ_in⟩ = L`. -/
theorem section16ComposedTreeReader_omegaToLeafSurj (input : Section16CompositionInput)
    (geom : Section16Geometry input) :
    RMRRTreeReaderOmegaToLeafSurj (section16ComposedAlgorithm input geom)
      (section16ComposedTreeReader input geom) := by
  classical
  intro tupleD a L
  -- Restrict `L` to `(outerLeaf, fiberIdx, ξ_in)`.
  set restricted :=
    (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).restrictLeafInOmega
      (section16ComposedTreeBranch input geom) L with hrestricted
  set outerLeaf := restricted.1 with houterLeaf
  set fiberIdx := restricted.2.1 with hfiberIdx
  set xi_in := restricted.2.2 with hxi_in
  set xi_out := geom.readerOmega (geom.outerTuple tupleD)
    ((input.numeric.outer.instanceOf (geom.outerTuple tupleD)).evalGraph.graph.label
      ((geom.outEdges (geom.outerTuple tupleD) a.1)
        (section16RecoverOuterIndex input geom tupleD a.1 outerLeaf)).1) with hxi_out
  refine ⟨(section16ComposedFiberToIndex input geom tupleD a.1 xi_out fiberIdx, xi_in), ?_⟩
  -- `omegaToLeaf ⟨i_out, ξ_in⟩ =
  --   extendLeafInOmega (outerLeafAtIndex i_out) ⟨indexToFiber i_out, ξ_in⟩`.
  show section16ComposedOmegaToLeaf input geom tupleD a
      (section16ComposedFiberToIndex input geom tupleD a.1 xi_out fiberIdx, xi_in) = L
  unfold section16ComposedOmegaToLeaf
  -- `outerLeafAtIndex i_out = outerLeaf` and `indexToFiber i_out = fiberIdx`.
  rw [section16ComposedRecoveredIndex_outerLeaf_eq input geom tupleD a.1
      (section16RecoverOuterIndex input geom tupleD a.1 outerLeaf) outerLeaf fiberIdx]
  rw [section16ComposedIndexToFiber_fiberToIndex_eq input geom tupleD a.1 xi_out fiberIdx]
  -- `L = extendLeafInOmega (restrict L).1 (restrict L).2` (reverse round-trip); the branch
  -- `(restricted.2.1, (_, restricted.2.2).2)` is defeq to `restricted.2` (Prod eta).
  show (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendLeafInOmega
      (section16ComposedTreeBranch input geom) restricted.1 restricted.2 = L
  exact (input.outerTree.treeShape (geom.outerTuple tupleD) a.1).extendLeafInOmega_restrictLeafInOmega
    (section16ComposedTreeBranch input geom) L

/-- **The composed reader's Def-7.5(5) soundness-direction reconstruction law**
(`RMRRTreeReaderReconstructLaw` on `section16ComposedTreeReader`).

For every per-left-vertex node-value table `na : T_a.Node → 𝔽` there is a composed left message
`σ` whose composed `leafEvalOf` table re-reads `na` along every ancestor path.  This follows from
`RMRRTreeReaderReconstructLaw_of_interpolation`: the composed graph-label evaluation law, the
leaf-projection surjectivity and the leaf-set surjectivity above combine with the per-leaf
path-interpolation hypothesis `hInterp` (the Reed-Muller interpolation through the path values,
which exists since `depth_out ≤ d₁'`, as in the paper's proof of Prop 18.4). -/
theorem section16ComposedTreeReader_reconstructLaw (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (hInnerGL : RMRPRTreeReaderGraphLabelEvalLaw input.numeric.inner input.innerTree)
    (hInner : RMRPRTreeReaderLeafProjSurjective input.numeric.inner input.innerTree)
    (hInterp : RMRRTreeReaderPathInterpolation (section16ComposedAlgorithm input geom)
      (section16ComposedTreeReader input geom)) :
    RMRRTreeReaderReconstructLaw (section16ComposedAlgorithm input geom)
      (section16ComposedTreeReader input geom) := by
  -- `leafProjSurjective` realizes the per-label interpolant family, and `graphLabelEval`
  -- reads the table back at the ancestor points; no inversion of `SigmaA.Decoded` is needed.
  exact RMRRTreeReaderReconstructLaw_of_interpolation
    (section16ComposedAlgorithm input geom) (section16ComposedTreeReader input geom)
    (section16ComposedTreeReader_graphLabelEvalLaw input geom hInnerGL)
    (section16ComposedTreeReader_leafProjSurjective input geom hInner)
    (section16ComposedTreeReader_omegaToLeafSurj input geom)
    hInterp

/-- **Determined §16 composition output.**

The bare (non-`Nonempty`) §16 composition output for a given geometry.  Unlike the
`Nonempty` wrapper `section16Composition`, this is a transparent `def`: its
`algorithm` is `section16ComposedAlgorithm input geom` and its `outputTree` is the
CONCRETE `section16ComposedTreeReader input geom`, both reducible by `rfl`.  This lets
the §9.3 step use the composed tree reader (and the §16 geometry behind it)
instead of the opaque `Classical.choice` witness of the `Nonempty` endpoint, as the §9.5
realization's reader-geometry fields require. -/
noncomputable def section16CompositionOutput (input : Section16CompositionInput)
    (geom : Section16Geometry input) :
    Section16CompositionOutput input where
  algorithm := section16ComposedAlgorithm input geom
  outputTree := section16ComposedTreeReader input geom
  source_eq := rfl
  sourceDomain_eq := rfl
  targetDomain_eq := rfl
  target_eq := rfl
  tupleArity_eq := rfl
  tupleCount_eq := rfl
  size_le := le_refl _
  block_eq := rfl
  degLeft_eq := rfl
  degRight_eq := rfl
  depth_eq := rfl
  deltaMin_eq := rfl
  listMax_eq := fun _ => rfl

/-- **The determined §16 output exposes the composed Def-7.5(1) graph-label
evaluation law.**  `section16CompositionOutput`'s `algorithm`/`outputTree` are `section16Composed*`
by `rfl`, so `section16ComposedTreeReader_graphLabelEvalLaw` applies verbatim. -/
theorem section16CompositionOutput_graphLabelEvalLaw (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (hInner : RMRPRTreeReaderGraphLabelEvalLaw input.numeric.inner input.innerTree) :
    RMRRTreeReaderGraphLabelEvalLaw (section16CompositionOutput input geom).algorithm
      (section16CompositionOutput input geom).outputTree :=
  section16ComposedTreeReader_graphLabelEvalLaw input geom hInner

/-- **The determined §16 output exposes the composed Def-7.5(3) leaf-projection
surjectivity.** -/
theorem section16CompositionOutput_leafProjSurjective (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (hInner : RMRPRTreeReaderLeafProjSurjective input.numeric.inner input.innerTree) :
    RMRRTreeReaderLeafProjSurjective (section16CompositionOutput input geom).algorithm
      (section16CompositionOutput input geom).outputTree :=
  section16ComposedTreeReader_leafProjSurjective input geom hInner

/-- **The determined §16 output exposes the composed Def-7.5(1) leaf-set
surjectivity.** -/
theorem section16CompositionOutput_omegaToLeafSurj (input : Section16CompositionInput)
    (geom : Section16Geometry input) :
    RMRRTreeReaderOmegaToLeafSurj (section16CompositionOutput input geom).algorithm
      (section16CompositionOutput input geom).outputTree :=
  section16ComposedTreeReader_omegaToLeafSurj input geom

/-- **The determined §16 output exposes the composed Def-7.5(5)
soundness-direction reconstruction law**, given the inner laws and the per-leaf
Reed-Muller path-interpolation existence `hInterp` (`RMRRTreeReaderPathInterpolation`): the
interpolation fact of the paper's proof of Prop 18.4 ("exists since `depth_out ≤ d₁'`"),
which holds for the concrete composed RM-RR target domain. -/
theorem section16CompositionOutput_reconstructLaw (input : Section16CompositionInput)
    (geom : Section16Geometry input)
    (hInnerGL : RMRPRTreeReaderGraphLabelEvalLaw input.numeric.inner input.innerTree)
    (hInner : RMRPRTreeReaderLeafProjSurjective input.numeric.inner input.innerTree)
    (hInterp : RMRRTreeReaderPathInterpolation (section16CompositionOutput input geom).algorithm
      (section16CompositionOutput input geom).outputTree) :
    RMRRTreeReaderReconstructLaw (section16CompositionOutput input geom).algorithm
      (section16CompositionOutput input geom).outputTree :=
  section16ComposedTreeReader_reconstructLaw input geom hInnerGL hInner hInterp

/--
Lemma 8.8 / Lemma 16.1 of the paper: the composition of an outer RM-RR
construction algorithm with an inner RM-RPR construction algorithm into a
composed RM-RR reader, with the displayed structural and quality bounds.
The statement takes the geometric setup
`geom : Section16Geometry input` (the construction's domains, maps and codeword data) and
covers all structural bounds (size, block, degleft/degright products, depth, the
`δ_min`/`l_max` formulas) and the list-decoding soundness after Prop 16.2.  The numeric
form `lemma161_rmRightReader_composition` derives its local geometry with
`Section16Geometry.ofInput` and then applies this theorem. -/
theorem section16Composition (input : Section16CompositionInput)
    (geom : Section16Geometry input) :
    Nonempty (Section16CompositionOutput input) :=
  ⟨section16CompositionOutput input geom⟩

/-- The §16 modular composition, translated to the numeric output shape
`Lemma161CompositionOutput`. -/
theorem section16Composition_to_lemma161 (input : Section16CompositionInput)
    (geom : Section16Geometry input) :
    Nonempty (Lemma161CompositionOutput input.numeric) := by
  rcases section16Composition input geom with ⟨out⟩
  exact ⟨Section16CompositionOutput.toLemma161 out⟩

/--
Lemma 16.1 output for the concrete degenerate admissible input.

This shows that the full §16 construction, including the geometry, produces the promised
output on a concrete input, so the hypotheses of the modular theorem can be met.
-/
theorem lemma161TrivialComposition :
    Nonempty (Lemma161CompositionOutput lemma161TrivialCompositionInput) := by
  exact section16Composition_to_lemma161
    section16TrivialCompositionInput trivialSection16Geometry

end

end
end PCP.MRTwoQuery
