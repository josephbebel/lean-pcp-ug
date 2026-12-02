import PCP.Composition.PaperSoundness
import PCP.MRTwoQuery.LDRC
import PCP.MRTwoQuery.TreePath
import PCP.MRTwoQuery.RMRRTreeReader
import PCP.MRTwoQuery.Section18.TreePathBridge
import PCP.MRTwoQuery.PointListDecoding

/-!
# Section 18 of Moshkovitz–Raz: composing RM-RR with RM ⋄ Had-LR (Lemmas 8.9 and 18.1)

This module formalizes the Section-18 composition, in Moshkovitz–Raz (*Two Query PCP with
Sub-Constant Error*), of an **outer** right-regular RM-RR construction algorithm (a Reed–Muller
Right Reader, Definition 7.5, together with its satisfiability-tree reader data) with an
**inner** right-regular `RM ⋄ Had`-LR construction algorithm (a Left Reader for Reed–Muller
concatenated with Hadamard), producing an edge-reading bipartite LDRC (locally decode/reject
code, Definition 6.12).

The numeric core of Lemma 18.1 is in `PCP.MRTwoQuery.LDRC`
(`lemma181ExplicitExponent`, `lemma181CompositionDeltaMin`, and their
positivity/`< 1` lemmas).  This file adds a *geometric* layer, mirroring
the paper's per-output satisfiability-tree / queried-point view that the
opaque `RMRRConstructionAlgorithm.instanceOf` does not expose, and restates
the Lemma 18.1 conclusion against it.  Everything numeric is forwarded through
`Section18CompositionInput.toLemma181Input` so the numeric lemmas apply unchanged.

The list-decoding **satisfaction step** (Proposition 18.4) uses the Hadamard Tree-Path
list extraction `hadamardTreePath_listExtraction` (from `PCP.MRTwoQuery.Section18.TreePathBridge`)
via `section18_satisfactionStep`.

The function-space left alphabet `Σ_A = Ω_out → Σ_{A_in},dec`
is `section18ComposedSigmaA`, defined via the general pointwise construction
`FunctionDomain.functionSpace`.

The file contains the product edge-reading graph, the completeness proof, the soundness
argument (Propositions 18.2–18.4), and the structural regularity properties of the product.
The main theorem, `lemma181_rmRight_hadamardLeft_composition_of_section9`, takes as hypotheses
the geometric data `Section18Geometry` and the §9 data `Section18Section9` (the read law
`Section18ReadBridge` and the target outer assignments of Proposition 18.4(a)).
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open Probability

/--
The complete input data for the Section-18 composition (Lemma 8.9 / Lemma 18.1):
the numeric `Lemma181CompositionInput` data together with the geometric
`RMRRTreeReaderData` view of the outer reader needed by the construction's
queried-point (step 2) and tree-SAT (step 8) steps.
-/
structure Section18CompositionInput where
  outerDiamond : RMHadamardDomainProfile
  outer : RMRRConstructionAlgorithm
  inner : RightRegularRMHadLRConstructionAlgorithm
  outerTree : RMRRTreeReaderData outer
  /-- Def-7.5 graph-label evaluation law for the supplied outer tree reader. -/
  outerTree_graphLabelEval :
    RMRRTreeReaderGraphLabelEvalLaw outer outerTree
  /-- Def-7.5(5) soundness-direction reconstruction law for the outer tree reader: every
  node-value table is realized by some decoded outer assignment whose codeword-evaluation
  table re-reads it.  For the §9.1 construction it holds by greedy completion; it is used
  by the §17/§18.4 σ-reconstruction (`concreteR2PerAoutSatDatum`). -/
  outerTree_reconstruct :
    RMRRTreeReaderReconstructLaw outer outerTree
  /-- Def-7.5(3) function-space surjectivity for the outer tree reader: every per-label
  outer-target message assignment is realized by some decoded `σ` whose leaf projection is it.
  Supplies the projection half of the §18.4 function-space σ-reconstruction. -/
  outerTree_leafProjSurj :
    RMRRTreeReaderLeafProjSurjective outer outerTree
  /-- Def-7.5(1) leaf-set surjectivity for the outer tree reader: every satisfiability-tree
  leaf is an image leaf `omegaToLeaf (readerOmega ω)`.  Lets the §18.4 tree-consistency
  obligation (which quantifies over all leaves) be reduced to the image leaves covered by
  the `GraphLabelEvalLaw` chain. -/
  outerTree_omegaToLeafSurj :
    RMRRTreeReaderOmegaToLeafSurj outer outerTree
  outerDiamond_rm_eq : outerDiamond.rm = outer.source
  inner_source_rm_eq : inner.source.rm = outer.target
  inner_subfield_eq : inner.source.subfieldCard = outerDiamond.subfieldCard
  inner_extensionDegree_eq : inner.source.extensionDegree = outerDiamond.extensionDegree
  outer_same_field : outer.source.fieldCard = outer.target.fieldCard
  inner_tupleArity_eq :
    inner.tupleArity = outer.params.degLeft * outer.tupleArity + outer.params.depth + 1
  inner_tupleCount_eq :
    inner.tupleCount = outer.target.fieldCard ^ (outer.target.dimension + 1)
  outer_depth_lt_decoding : outer.params.depth < outer.target.decodingDegree
  outer_list_polynomial : PolynomialListBoundWitness outer.quality.listMax.bound
  inner_list_polynomial : PolynomialListBoundWitness inner.quality.listMax.bound
  /-- In the paper, `δ_min,in` is set small enough that the inner error δ_in is
  admissible, i.e. `δ_min,in · (c_in + 2) < 1`.  Used by `toLemma181Input`. -/
  inner_deltaMin_small :
    inner.quality.deltaMin * (inner_list_polynomial.constant + 2) < 1
  /-- `δ_min` (via field/subfield cardinalities) is small enough that the §18
  inner-code distance reabsorption `l'_in·l_in·ρ ≤ δ` holds, i.e. `U · K < 1` with
  `U := d'/|𝔽| + 1/|𝕃|` and `K := (c_in+2)·c_in·(c_in+2)^{e_in}`.  Used by
  `toLemma181Input`. -/
  inner_code_small :
    ((inner.source.rm.decodingDegree : ℝ) / (inner.source.rm.fieldCard : ℝ)
        + 1 / (inner.source.subfieldCard : ℝ))
      * ((inner_list_polynomial.constant + 2)
          * (inner_list_polynomial.constant
              * Real.rpow (inner_list_polynomial.constant + 2) inner_list_polynomial.exponent))
      < 1

/--
Forget the geometric layer and recover the numeric core
`Lemma181CompositionInput`, so the explicit-exponent and `δ_min` lemmas of
`PCP.MRTwoQuery.LDRC` apply verbatim.
-/
def Section18CompositionInput.toLemma181Input (input : Section18CompositionInput) :
    Lemma181CompositionInput :=
  { outerDiamond := input.outerDiamond
    outer := input.outer
    inner := input.inner
    outerDiamond_rm_eq := input.outerDiamond_rm_eq
    inner_source_rm_eq := input.inner_source_rm_eq
    inner_subfield_eq := input.inner_subfield_eq
    inner_extensionDegree_eq := input.inner_extensionDegree_eq
    outer_same_field := input.outer_same_field
    inner_tupleArity_eq := input.inner_tupleArity_eq
    inner_tupleCount_eq := input.inner_tupleCount_eq
    outer_depth_lt_decoding := input.outer_depth_lt_decoding
    outer_list_polynomial := input.outer_list_polynomial
    inner_list_polynomial := input.inner_list_polynomial
    inner_deltaMin_small := input.inner_deltaMin_small
    inner_code_small := input.inner_code_small }

/-- The output promised by the Section-18 composition (Lemma 8.9 / Lemma 18.1),
stated against the geometric input.  All numeric bounds are phrased through
`input.toLemma181Input` so the numeric lemmas of `PCP.MRTwoQuery.LDRC` discharge them. -/
structure Section18CompositionOutput (input : Section18CompositionInput) (c : ℝ) where
  algorithm : EdgeReadingLDRCConstructionAlgorithm
  exponent_pos : 0 < c
  source_eq : algorithm.source = input.outerDiamond
  tupleArity_eq : algorithm.tupleArity = input.outer.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.outer.tupleCount
  rightAlphabet_card_eq :
    ∀ tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
        algorithm.sourceDomain.Point,
      @Fintype.card (algorithm.instanceOf tuple).SigmaB.Decoded inferInstance =
        @Fintype.card input.inner.uniformStructure.SigmaB.Decoded inferInstance
  size_le : algorithm.params.size ≤ input.outer.params.size * input.inner.params.size
  block_le : algorithm.params.block ≤ input.outer.params.degLeft * input.inner.params.block
  degLeft_le : algorithm.params.degLeft ≤ input.outer.params.degLeft * input.inner.params.degLeft
  degRight_le :
    algorithm.params.degRight ≤ input.outer.params.degRight * input.inner.params.degRight
  deltaMin_eq : algorithm.quality.deltaMin = lemma181CompositionDeltaMin input.toLemma181Input c
  listMax_polynomial : PolynomialListBoundWitness algorithm.quality.listMax.bound

/-- The Section-18 outer satisfiability tree at a fixed outer left vertex
(projection of the input's `outerTree`); by `treeShape_depth_eq` its depth is
the constant `depth_out`. -/
def section18OuterTreeShape (input : Section18CompositionInput)
    (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point)
    (a : (input.outer.instanceOf tuple).evalGraph.graph.A) : RegularTreeShape :=
  input.outerTree.treeShape tuple a

/--
The Hadamard Tree-Path game of the satisfaction step (Proposition 18.4) at a
fixed outer left vertex `a_out`: the tree is the outer satisfiability tree
`T_{a_out}`, the code is the Hadamard linear code over the subfield `K = L`
with message/position space `V`, range `V →ₗ[K] K` (the paper's `F`), and
encoding `g ↦ g x`.
-/
def Section18CompositionInput.hadamardGameAt (input : Section18CompositionInput)
    (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point)
    (a : (input.outer.instanceOf tuple).evalGraph.graph.A)
    (K V : Type) [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] :
    TreePathGame :=
  hadamardTreePathGame (input.outerTree.treeShape tuple a) K V

/--
**Section-18 satisfaction step (Proposition 18.4).**  For a threshold `δT ≥ δ_min^T` with
`δT < 1`, every tree/path strategy pair on the outer satisfiability tree's Hadamard game admits
a list of `≤ 2/δT^{2^depth_out}` node assignments leaving unexplained accept
mass strictly below `δT`.

This is `hadamardTreePath_listExtraction` restated at the `hadamardGameAt`
shape (an unfold-to-`rfl`), so that the Section-17 result applies directly in
the Lemma 18.1 soundness analysis.  The strategies `T, P` are built from the
composed graph's tree-SAT constraint and the per-leaf path consistency inside
the soundness argument.
-/
theorem section18_satisfactionStep (input : Section18CompositionInput)
    (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point)
    (a : (input.outer.instanceOf tuple).evalGraph.graph.A)
    (K V : Type) [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)]
    {δT : ℝ}
    (hδ : (input.hadamardGameAt tuple a K V).deltaMin ≤ δT) (hδ1 : δT < 1)
    (T : (input.hadamardGameAt tuple a K V).TreeStrategy)
    (P : (input.hadamardGameAt tuple a K V).PathStrategy) :
    ∃ assignments : List (input.hadamardGameAt tuple a K V).NodeAssignment,
      (assignments.length : ℝ) ≤ (input.hadamardGameAt tuple a K V).listMax δT ∧
        (input.hadamardGameAt tuple a K V).unexplainedAcceptProbability T P assignments < δT :=
  hadamardTreePath_listExtraction (input.outerTree.treeShape tuple a) K V hδ hδ1 T P

/--
The inner right-regular RM◇Had-LR reader, viewed as a generic LDRC (paper step 1,
the inner instance for a queried-point tuple `tuple_in`): its left-reader output
`(inner.instanceOf tuple_in).toLeftReader`, forgotten to a `GenericLDRC`.  This is
the object the Section-18 projection step (Proposition 18.3) runs the A-side list
decoder on.
-/
def section18InnerGeneric (input : Section18CompositionInput)
    (tuple_in : Fin input.inner.tupleCount → Fin input.inner.tupleArity →
      input.inner.sourceDomain.Point) :
    GenericLDRC input.inner.sourceDomain :=
  (input.inner.output tuple_in).toGeneric

/--
**Section-18 projection step (Proposition 18.3).**  Applying Proposition 6.11 (the A-side
list decoder) to the inner reader `section18InnerGeneric` turns every inner left
assignment `C_A` into a list of `≤ (1/δ)·l_max(δ²)` decoded inner functions whose
complement bad event — `e` satisfied under `(C_A, C_B)` yet reading none of the
listed functions — has probability `≤ (soundnessConstant+1)·δ`, for every inner
right assignment `C_B`.

This restates `proposition611_listDecoding_for_A_assignment` at the inner-reader
shape, for use in the Lemma 18.1 soundness analysis alongside
`section18_satisfactionStep`.
-/
theorem section18_projectionStep (input : Section18CompositionInput)
    (tuple_in : Fin input.inner.tupleCount → Fin input.inner.tupleArity →
      input.inner.sourceDomain.Point)
    (CA : (section18InnerGeneric input tuple_in).evalGraph.graph.A →
      (section18InnerGeneric input tuple_in).SigmaA.Decoded)
    {δ : ℝ}
    (hδ : Real.sqrt (section18InnerGeneric input tuple_in).quality.deltaMin ≤ δ)
    (hδ1 : δ < 1) :
    ∃ messages : List input.inner.sourceDomain.Decoded,
      (messages.length : ℝ) ≤
        (1 / δ) *
          (section18InnerGeneric input tuple_in).quality.listMax.bound (δ ^ (2 : ℕ)) ∧
        ∀ CB : (section18InnerGeneric input tuple_in).evalGraph.graph.B →
            (section18InnerGeneric input tuple_in).SigmaB.Decoded,
          @Probability.eventProb (section18InnerGeneric input tuple_in).evalGraph.graph.Edge
              (section18InnerGeneric input tuple_in).evalGraph.graph.fintypeEdge
            (fun e =>
              (section18InnerGeneric input tuple_in).evalGraph.SatisfiesEdgeUnder CA CB e ∧
                ∀ f, f ∈ messages →
                  ¬ (section18InnerGeneric input tuple_in).evalGraph.ReadsUnder CA CB e f)
            ≤ ((section18InnerGeneric input tuple_in).soundnessConstant + 1) * δ :=
  (section18InnerGeneric input tuple_in).proposition611_listDecoding_for_A_assignment CA hδ hδ1

/--
**Section-18 outer soundness step** (Proposition 18.2):
the outer RM-RR `instanceOf` is a `RightReaderLDRC`, whose `listDecoding` gives, for
every right assignment and `δ ≥ δ_min,out`, a list of `≤ l_max,out(δ)` decoded source
messages whose complement bad event has probability `≤ soundnessConstant_out·δ`.  A
direct restatement, used alongside `section18_projectionStep`/`section18_satisfactionStep`.
-/
theorem section18_outerSoundnessStep (input : Section18CompositionInput)
    (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point)
    (CB : (input.outer.instanceOf tuple).evalGraph.graph.B →
      input.outer.targetDomain.Decoded)
    {δ : ℝ} (hd : (input.outer.instanceOf tuple).quality.deltaMin ≤ δ)
    (hd1 : δ < 1) :
    ∃ messages : List input.outer.sourceDomain.Decoded,
      (messages.length : ℝ) ≤ (input.outer.instanceOf tuple).quality.listMax.bound δ ∧
        ∀ CA : (input.outer.instanceOf tuple).evalGraph.graph.A →
            (input.outer.instanceOf tuple).SigmaA.Decoded,
          @Probability.eventProb (input.outer.instanceOf tuple).evalGraph.graph.Edge
              (input.outer.instanceOf tuple).evalGraph.graph.fintypeEdge
              (fun e : (input.outer.instanceOf tuple).evalGraph.graph.Edge =>
                (input.outer.instanceOf tuple).evalGraph.graph.SatisfiesEdgeUnder CA CB e ∧
                  ∀ f, f ∈ messages →
                    ¬ (input.outer.instanceOf tuple).evalGraph.EdgeReadsUnder CA CB e f)
              ≤ (input.outer.instanceOf tuple).soundnessConstant * δ :=
  (input.outer.instanceOf tuple).listDecoding CB hd hd1

/--
The **queried-point slot layout** (paper step 2): the inner reader's
`k' = degleft_out·k + depth_out + 1` tuple positions split into three ordered
blocks —

* `(Fin degleft_out × Fin k)` — the `degleft_out·k` *vertex* queried points
  (`k` points for each of the `degleft_out` neighbors of `a_out`);
* `Fin depth_out` — the `depth_out` *path* queried points along the tree path;
* `Fin 1` — the single *random* queried point `⟨x,y⟩`.

This equiv is used by `section18QueriedPoints`
(to place each slot) and by the composed graph's `eval` truncation (to pick out
the `k` vertex-queried positions for an outer edge).  It depends
only on the arithmetic identity `inner_tupleArity_eq`. -/
def section18SlotEquiv (input : Section18CompositionInput) :
    Fin input.inner.tupleArity ≃
      ((Fin input.outer.params.degLeft × Fin input.outer.tupleArity) ⊕
        Fin input.outer.params.depth) ⊕ Fin 1 :=
  (finCongr input.inner_tupleArity_eq).trans <|
    (finSumFinEquiv (m := input.outer.params.degLeft * input.outer.tupleArity +
        input.outer.params.depth) (n := 1)).symm.trans <|
      Equiv.sumCongr
        ((finSumFinEquiv (m := input.outer.params.degLeft * input.outer.tupleArity)
          (n := input.outer.params.depth)).symm.trans
          (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))
        (Equiv.refl (Fin 1))

/--
The **geometric realization data** of the Section-18 composition.

Because the framework keeps domains abstract (`FunctionDomain.Point` is an opaque
type and `RMHadamardDomainProfile` is purely numeric), the paper's geometric
`F^w × L^τ` view of the queried points cannot be *derived* from the outer/inner
readers — it must be *supplied* as additional data (as `RMRRTreeReaderData`
supplies the outer tree/eval view).

The fields, keyed to the paper's step-2 queried-point construction:

* `L` — the subfield `𝕃 ⊆ 𝔽` (extension degree `τ = inner.source.extensionDegree`);
* `innerPointEquiv` — the `D₁◇ = F^w × L^τ` decomposition of the inner source
  point space, used to *build* a queried point `⟨p, y⟩` and to *read off* the
  Hadamard coordinate of the index point;
* `composedDomain` / `composedPointEquiv` — the composed source domain
  `D◇ = F^m × L^τ` (the construction's `D`) and its decomposition, used to derive
  the outer `F^m` tuple and to extract the `L^τ` coordinates `y_{i,j}`;
* `randomPoint` — the `|F|^{w+1}`-indexed family of random queried points
  `⟨x, y⟩` (the index point of each `k'`-tuple).

The outer outgoing-edge enumeration, the identifications of `Ω_out` with leaves and labels,
target-domain tuple-evaluation points, and the target-domain tuple-evaluation law are supplied
by `input.outerTree`, since they are Def. 7.5 RM-RR reader data.  The remaining
fields are the composition-specific consistency identities used in
completeness/soundness. -/
structure Section18Geometry (input : Section18CompositionInput) where
  /-- The subfield `𝕃 ⊆ 𝔽`. -/
  L : Type
  /-- `𝕃` is finite. -/
  fintypeL : Fintype L
  /-- `𝕃` has decidable equality. -/
  decEqL : DecidableEq L
  /-- `D₁◇ = F^w × L^τ`: decomposition of the inner source point space. -/
  innerPointEquiv : input.inner.sourceDomain.Point ≃
    input.outer.targetDomain.Point × (Fin input.inner.source.extensionDegree → L)
  /-- The composed source domain `D◇ = F^m × L^τ` (the construction's `D`). -/
  composedDomain : FunctionDomain
  /-- `D◇ = F^m × L^τ`: decomposition of the composed source point space. -/
  composedPointEquiv : composedDomain.Point ≃
    input.outer.sourceDomain.Point × (Fin input.inner.source.extensionDegree → L)
  /-- The composed source values and the inner source values are both the subfield
  `𝕃`; this identifies them (used by the evaluation truncation). -/
  composedValueEquiv : input.inner.sourceDomain.Value ≃ composedDomain.Value
  /-- The `|F|^{w+1}`-indexed random queried points `⟨x, y⟩`. -/
  randomPoint : Fin input.inner.tupleCount → input.inner.sourceDomain.Point
  /-- Non-degeneracy: the inner left-vertex set `A_in` is non-empty (so the inner
  graph has vertices, making the composed tuple multiplicity positive). -/
  innerANonempty : Nonempty input.inner.uniformStructure.A
  /-- Non-degeneracy: the inner source point space is non-empty (so an inner
  query tuple exists, giving the inner size bound). -/
  innerPointNonempty : Nonempty input.inner.sourceDomain.Point
  /-- The inner-source codeword for the LEFT side of `I = ⟨a_out, ξ_out⟩`
  (paper, completeness): the `RM ⋄ Had` encoding (concatenation with the
  𝕃-Hadamard encoding) of `proj_{G_out}(a_out, C_{A_out}(a_out), ξ_out)`, supplied
  as a function of the composed codeword `f`. -/
  innerLeftCodeword :
    (f : composedDomain.Encoded) →
      (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
        input.outer.sourceDomain.Point) →
      (input.outer.instanceOf tuple).evalGraph.graph.A → input.outerTree.Omega →
        input.inner.sourceDomain.Encoded
  /-- The inner-source codeword for the RIGHT side of `b_out` (paper,
  completeness): the `RM ⋄ Had` encoding of `C_{B_out}(b_out)`. -/
  innerRightCodeword :
    (f : composedDomain.Encoded) →
      (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
        input.outer.sourceDomain.Point) →
      (input.outer.instanceOf tuple).evalGraph.graph.B → input.inner.sourceDomain.Encoded
  /-- Completeness consistency: on an outer edge `e_out`, the
  left codeword of `I = ⟨left e_out, readerOmega(label e_out)⟩` equals the right
  codeword of `right e_out` (both are the `RM ⋄ Had` encoding of `C_{B_out}(b_out)
  = proj_{G_out}(a_out, C_{A_out}(a_out), ξ_out)`, by outer edge satisfaction).
  This makes the composed projection land on `C_B`. -/
  innerCodeword_consistency :
    ∀ (f : composedDomain.Encoded)
      (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
        input.outer.sourceDomain.Point)
      (e_out : (input.outer.instanceOf tuple).evalGraph.graph.Edge),
      innerLeftCodeword f tuple ((input.outer.instanceOf tuple).evalGraph.graph.left e_out)
          (input.outerTree.readerOmega tuple
            ((input.outer.instanceOf tuple).evalGraph.graph.label e_out))
        = innerRightCodeword f tuple ((input.outer.instanceOf tuple).evalGraph.graph.right e_out)
  /-- Reading consistency (the 𝔽-value identity of the paper's completeness argument): on the
  concrete outer query edge `e_out`, the inner left codeword for
  `I = ⟨left e_out, readerOmega (label e_out)⟩` evaluated at the *vertex* queried
  point `⟨p_q, y⟩` of `right e_out` carries — across `composedValueEquiv` — to
  `f`'s value at the composed tuple point.  The edge is part of the statement
  because the paper's `ξ_out` and `b_out` are not arbitrary independent data:
  they are exactly the reader image and right endpoint of a single outer edge. -/
  reading_consistency :
    ∀ (f : composedDomain.Encoded)
      (tupleD' : Fin input.outer.tupleCount → Fin input.outer.tupleArity → composedDomain.Point)
      (e_out : (input.outer.instanceOf
          (fun i j => (composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.Edge)
      (q : Fin input.outer.tupleArity),
      composedValueEquiv
        ((FunctionDomain.encodedToDecoded input.inner.sourceDomain
            (innerLeftCodeword f (fun i j => (composedPointEquiv (tupleD' i j)).1)
              ((input.outer.instanceOf
                (fun i j => (composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.left e_out)
              (input.outerTree.readerOmega
                (fun i j => (composedPointEquiv (tupleD' i j)).1)
                ((input.outer.instanceOf
                  (fun i j => (composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.label
                    e_out)))).1
          (innerPointEquiv.symm
            (input.outerTree.targetEvalPoints
              (fun i j => (composedPointEquiv (tupleD' i j)).1)
              ((input.outer.instanceOf
                (fun i j => (composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.right e_out)
              q,
              (composedPointEquiv (tupleD'
                ((input.outer.instanceOf
                  (fun i j => (composedPointEquiv (tupleD' i j)).1)).evalGraph.tupleIndex
                    ((input.outer.instanceOf
                      (fun i j => (composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.right
                        e_out))
                q)).2)))
        = (f.1) (tupleD'
            ((input.outer.instanceOf
              (fun i j => (composedPointEquiv (tupleD' i j)).1)).evalGraph.tupleIndex
                ((input.outer.instanceOf
                  (fun i j => (composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.right e_out))
            q)
  /-- Satisfaction consistency: for each `a_out`, `a_in` there is an
  𝕃-node assignment `nodeVal` (the Hadamard projection, at `a_in`, of the outer
  tree-satisfying assignment) such that the inner left codeword evaluated at the *path*
  queried point `⟨P_{a_out,ξ_out}(h), y(a_in)⟩` equals `nodeVal` of `ξ_out`'s ancestor at
  depth `h`.  Phrased over the queried-point components (path slot). -/
  satisfaction_consistency :
    ∀ (f : composedDomain.Encoded)
      (tupleD' : Fin input.outer.tupleCount → Fin input.outer.tupleArity → composedDomain.Point)
      (a_out : (input.outer.instanceOf
          (fun i j => (composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.A)
      (a_in : input.inner.uniformStructure.A),
      ∃ nodeVal : (input.outerTree.treeShape
          (fun i j => (composedPointEquiv (tupleD' i j)).1) a_out).Node →
          input.inner.sourceDomain.Value,
        ∀ (ξ_out : input.outerTree.Omega) (h : Fin input.outer.params.depth),
          (FunctionDomain.encodedToDecoded input.inner.sourceDomain
              (innerLeftCodeword f (fun i j => (composedPointEquiv (tupleD' i j)).1) a_out ξ_out)).1
            (innerPointEquiv.symm
              (input.outerTree.pointSpec (fun i j => (composedPointEquiv (tupleD' i j)).1) a_out
                  (input.outerTree.omegaToLeaf
                    (fun i j => (composedPointEquiv (tupleD' i j)).1) a_out ξ_out) h,
                (innerPointEquiv (randomPoint (input.inner.uniformStructure.tupleIndex a_in))).2))
          = nodeVal ((input.outerTree.treeShape
              (fun i j => (composedPointEquiv (tupleD' i j)).1) a_out).nodeAt
              (input.outerTree.omegaToLeaf
                (fun i j => (composedPointEquiv (tupleD' i j)).1) a_out ξ_out)
              ⟨h.1, by rw [input.outerTree.treeShape_depth_eq]; exact Nat.lt_succ_of_lt h.2⟩)
  /-- **Uniform inner soundness constant** (paper: "uniformity in the
  encoding and list decoding" of the inner construction — not Proposition 18.3,
  which is the projection step `section18_projectionStep`): the inner reader's
  `O(δ)` soundness constant is a property of the *construction*, uniform across all
  input tuples.  It comes from the inner RM⋄Had-LR list-decoding/soundness argument
  (the low-degree and linearity tests) and is supplied as a single real upper bound on every
  inner instance's `soundnessConstant`.  This is what lets the composed reader carry a
  single `soundnessConstant` even though the soundness fiber reduction runs the
  inner reader on a different queried-point tuple for each outer edge `e_out`
  (whose `(inner.instanceOf …).soundnessConstant` is otherwise a per-instance field
  with no built-in uniformity). -/
  innerSoundnessConstant : ℝ
  /-- The uniform inner soundness constant is nonnegative (a soundness constant is
  a probability multiplier). -/
  innerSoundnessConstant_nonneg : 0 ≤ innerSoundnessConstant
  /-- Every inner instance's soundness constant is at most the uniform bound.
  Since `section18InnerInstance … e_out = input.inner.instanceOf (queried points)`
  for every `e_out`, this dominates the per-`e_out` inner soundness constants in the
  fiber reduction. -/
  inner_soundnessConstant_le :
    ∀ tuple_in : Fin input.inner.tupleCount → Fin input.inner.tupleArity →
        input.inner.sourceDomain.Point,
      (input.inner.instanceOf tuple_in).soundnessConstant ≤ innerSoundnessConstant
  /-- **(T1) The Reed-Muller codeword associated with an inner-source decoded message**
  ("the Reed-Muller codeword associated with `f_{b_out,i}`").  Each
  inner list-decoded message `f_{b_out,i} ∈ 𝒟₁◇_dec = inner.sourceDomain.Decoded` is
  identified with an outer **target** decoded message `∈ 𝒟_dec = outer.targetDomain.Decoded`.
  The per-`b_out` outer-target assignment `C_{B_out,i}` of the soundness message list is
  recovered downstream as `b_out ↦ innerMsgToOuterTarget (f_{b_out,i})`; the codeword
  *associated with a single message* is itself `b_out`-independent, so this map takes only
  the message. -/
  innerMsgToOuterTarget :
    input.inner.sourceDomain.Decoded → input.outer.targetDomain.Decoded
  /-- **(T2) The composed message transport**: an outer source
  decoded message `f_{i,j} ∈ 𝒟_dec = outer.sourceDomain.Decoded` is identified with a
  composed decoded message `∈ 𝒟◇_dec = composedDomain.Decoded` — "the concatenation of
  `f_{i,j}` with the Hadamard encoding over `𝕃`".  This is the map producing each element
  of the soundness `messages : List composedDomain.Decoded`. -/
  messageTransport :
    input.outer.sourceDomain.Decoded → composedDomain.Decoded
  /-- Non-degeneracy: the inner source domain has at least one decoded message, so
  the soundness message list's per-index padding ("we pad the list
  arbitrarily") has a default element.  A real `RM ⋄ Had` inner reader trivially
  satisfies this (its code is non-empty); the companion of `innerPointNonempty` /
  `innerANonempty`. -/
  innerSourceDecodedNonempty : Nonempty input.inner.sourceDomain.Decoded
  /-- The fiber multiplicity of the random queried-point family `randomPoint`. -/
  randomPointMultiplicity : ℕ
  /-- **Random-slot equidistribution** ("the last pair in
  `tup_{G_in^I}(a_in)` is uniformly distributed in `F^w × L^τ`"): every inner source
  point is the random queried point `randomPoint i` of exactly `randomPointMultiplicity`
  tuple indices `i`.  This is the regular-fiber datum that makes the random queried point
  uniform when the inner edge is uniform (used by the BAD₂ relative-distance bound). -/
  randomPoint_regular :
    ∀ p : input.inner.sourceDomain.Point,
      Fintype.card {i : Fin input.inner.tupleCount // randomPoint i = p} = randomPointMultiplicity
  /-- **(BAD₂) The relative agreement bound of the inner `RM ⋄ Had` source code**
  (paper: "by the distance property of the concatenation of the Reed-Muller
  code and the Hadamard code"; relative distance `1 - (d'/|𝔽| + 1/|𝕃|)`).  Two distinct
  inner decoded messages `f ≠ g ∈ 𝒟₁◇_dec = inner.sourceDomain.Decoded` agree on at most
  `innerCodeRelativeDistance` fraction of inner source points.  This is the per-pair input
  of the §18 BAD₂ pairwise bound (combined with `section18_randomPointMarginal`, which
  makes the random queried point uniform on a uniform inner edge).  It is a field here; for
  a concrete inner `RM ⋄ Had`-LR construction it follows from `concatCode_agreement_le`
  (`α = d'/|𝔽|` RM base distance, `β = 1/|𝕃|` 𝕃-Hadamard distance) by transporting through
  `innerPointEquiv`. -/
  innerCodeRelativeDistance : ℝ
  /-- The relative agreement bound is nonnegative (a probability fraction). -/
  innerCodeRelativeDistance_nonneg : 0 ≤ innerCodeRelativeDistance
  /-- The stored agreement bound is at most the `RM ⋄ Had` agreement fraction
  `d'/|𝔽| + 1/|𝕃|`; `d' = inner.source.rm.decodingDegree`,
  `|𝔽| = inner.source.rm.fieldCard`, `|𝕃| = inner.source.subfieldCard`. -/
  innerCodeRelativeDistance_le :
    innerCodeRelativeDistance ≤
      (input.inner.source.rm.decodingDegree : ℝ) / (input.inner.source.rm.fieldCard : ℝ)
        + 1 / (input.inner.source.subfieldCard : ℝ)
  /-- Distinct inner decoded messages agree on at most `innerCodeRelativeDistance`
  fraction of inner source points (the `RM ⋄ Had` relative-distance spec). -/
  inner_code_relative_distance :
    ∀ f g : input.inner.sourceDomain.Decoded, f ≠ g →
      Probability.eventProb (fun p : input.inner.sourceDomain.Point => f.1 p = g.1 p)
        ≤ innerCodeRelativeDistance

namespace Section18Geometry

/-- The `degleft_out` outgoing edges of `a_out`, enumerated by the outer RM-RR
reader data for the composed-label construction. -/
abbrev outEdges (_geom : Section18Geometry input)
    (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point)
    (a : (input.outer.instanceOf tuple).evalGraph.graph.A) :
    Fin input.outer.params.degLeft ≃
      {e : (input.outer.instanceOf tuple).evalGraph.graph.Edge //
        (input.outer.instanceOf tuple).evalGraph.graph.left e = a} :=
  input.outerTree.outEdges tuple a

/-- The outer graph label type identified with the Def-7.5 reader leaf set
`Ω_out`, supplied by the outer RM-RR tree-reader data. -/
abbrev readerOmega (_geom : Section18Geometry input)
    (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point) :
    (input.outer.instanceOf tuple).evalGraph.graph.Omega → input.outerTree.Omega :=
  input.outerTree.readerOmega tuple

/-- The reader leaf-set element identified with the concrete leaf of the outer
satisfiability tree `T_a`, supplied by the outer RM-RR tree-reader data. -/
abbrev omegaToLeaf (_geom : Section18Geometry input)
    (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point)
    (a : (input.outer.instanceOf tuple).evalGraph.graph.A) :
    input.outerTree.Omega → (input.outerTree.treeShape tuple a).Leaf :=
  input.outerTree.omegaToLeaf tuple a

/-- The `k` target-domain vertex-query points `p_1,…,p_k ∈ F^w` of each outer
right vertex, supplied by the Def. 7.5 tuple-evaluation law of the outer reader. -/
abbrev targetEvalPoints (_geom : Section18Geometry input)
    (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point) :
    (input.outer.instanceOf tuple).evalGraph.graph.B →
      Fin input.outer.tupleArity → input.outer.targetDomain.Point :=
  input.outerTree.targetEvalPoints tuple

/-- The Def. 7.5 tuple-evaluation law of the outer RM-RR reader, exposed through
the §18 geometry notation. -/
theorem outer_eval_targetEvalPoints (geom : Section18Geometry input)
    (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point)
    (b : (input.outer.instanceOf tuple).evalGraph.graph.B)
    (σ : input.outer.targetDomain.Decoded)
    (j : Fin input.outer.tupleArity) :
    (input.outer.instanceOf tuple).evalGraph.eval b σ j =
      input.outerTree.valueEquiv (σ.1 (geom.targetEvalPoints tuple b j)) :=
  input.outerTree.eval_targetEvalPoints tuple b σ j

/-- The outer `F^m` tuple induced by a composed `D◇`-tuple (paper step 1): project each composed
point `⟨x,y⟩` to its `x ∈ F^m` component. -/
def outerTuple (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point) :
    Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point :=
  fun i j => (geom.composedPointEquiv (tupleD i j)).1

end Section18Geometry

/--
**The queried points of `I = ⟨a_out, ξ_out⟩`** (paper step 2):
the `|F|^{w+1}`-indexed collection of `k'`-tuples in `F^w × L^τ` that the inner
algorithm is invoked on.  For an index `i` and slot `j` decomposed by
`section18SlotEquiv`:

* **vertex** slot `⟨e, q⟩` — the `q`-th target eval point `p_q` of the right
  endpoint `b_out` of `a_out`'s `e`-th outgoing edge, paired with the `L^τ`
  coordinate `y_{i_b,q}` read off `b_out`'s composed tuple;
* **path** slot `h` — the ancestor point `P_{a_out,ξ_out}(h)` paired with the
  index point's Hadamard coordinate;
* **random** slot — the `i`-th random point `⟨x, y⟩`.

This is the data the composed graph's dependent edge type feeds to
`inner.instanceOf` (the inner instance `G_in^I`). -/
def section18QueriedPoints (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
    (xi_out : input.outerTree.Omega) :
    Fin input.inner.tupleCount → Fin input.inner.tupleArity →
      input.inner.sourceDomain.Point :=
  fun i j =>
    let tupleOut := geom.outerTuple input tupleD
    let Gout := (input.outer.instanceOf tupleOut).evalGraph
    match section18SlotEquiv input j with
    | Sum.inl (Sum.inl ⟨e, q⟩) =>
        -- vertex queried point ⟨p_q, y_{i_b,q}⟩
        let edge := (geom.outEdges tupleOut a_out e).1
        let b_out := Gout.graph.right edge
        let p := geom.targetEvalPoints tupleOut b_out q
        let y := (geom.composedPointEquiv (tupleD (Gout.tupleIndex b_out) q)).2
        geom.innerPointEquiv.symm (p, y)
    | Sum.inl (Sum.inr h) =>
        -- path queried point ⟨P_{a_out,ξ_out}(h), y⟩
        let leaf := geom.omegaToLeaf tupleOut a_out xi_out
        let p := input.outerTree.pointSpec tupleOut a_out leaf h
        let y := (geom.innerPointEquiv (geom.randomPoint i)).2
        geom.innerPointEquiv.symm (p, y)
    | Sum.inr _ =>
        -- random queried point ⟨x, y⟩
        geom.randomPoint i

/--
**The inner instance `G_in^I` at a vertex–label pair** (paper step 3): invoke the inner RM◇Had-LR
algorithm on the queried points of `I = ⟨a_out, ξ_out⟩`.  Keyed by `⟨a_out, ξ_out⟩` directly (not by
an edge) so the composed graph's `proj`/`sat`, whose label `ξ_out` ranges freely, can name it. -/
def section18InnerInstanceAt (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
    (xi_out : input.outerTree.Omega) :
    UniformLeftReaderLDRC input.inner.sourceDomain input.inner.tupleArity
      input.inner.tupleCount input.inner.uniformStructure
      (section18QueriedPoints input geom tupleD a_out xi_out) :=
  input.inner.instanceOf _

/--
**The inner instance `G_in^I` for an outer edge** (paper step 3): the instance at
`I = ⟨left e_out, label e_out⟩`, whose edge set `E_in^I` is the inner factor of
the composed graph's dependent edge type. -/
def section18InnerInstance (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    UniformLeftReaderLDRC input.inner.sourceDomain input.inner.tupleArity
      input.inner.tupleCount input.inner.uniformStructure
      (section18QueriedPoints input geom tupleD
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
        (geom.readerOmega (geom.outerTuple input tupleD)
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label
            e_out))) :=
  section18InnerInstanceAt input geom tupleD
    ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
    (geom.readerOmega (geom.outerTuple input tupleD)
      ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out))

/--
The composed left alphabet `Σ_A = Ω_out → Σ_{A_in},dec` as a `FunctionDomain`
(paper step 6): a left label assigns, to each outer label
`ω_out ∈ Ω_out`, a decoded inner left-alphabet symbol.
-/
def section18ComposedSigmaA (input : Section18CompositionInput) : FunctionDomain :=
  @FunctionDomain.functionSpace input.outerTree.Omega input.outerTree.omegaFintype
    input.outerTree.omegaDecEq input.inner.uniformStructure.SigmaA

/-- Cardinality of the decoded §18 composed left alphabet. -/
theorem section18ComposedSigmaA_decoded_card (input : Section18CompositionInput) :
    Fintype.card (section18ComposedSigmaA input).Decoded =
      Fintype.card input.inner.uniformStructure.SigmaA.Decoded ^
        Fintype.card input.outerTree.Omega := by
  exact FunctionDomain.functionSpace_decoded_card input.outerTree.Omega
    input.inner.uniformStructure.SigmaA

/--
The §18 composed left alphabet has logarithmic size at most
`degleft_out * block_in * scale`, assuming the inner reader's advertised block,
multiplied by the same nonnegative scale, bounds its decoded left alphabet.

This formalizes the paper line after the §18 alphabet definition:
`Σ_A = Ω_out → Σ_{A_in,dec}` and `|Ω_out| ≤ degleft_out`.
-/
theorem section18ComposedSigmaA_logNatSize_le
    (input : Section18CompositionInput)
    (scale : ℝ) (hscale : 0 ≤ scale)
    (hinner :
      PCP.logNatSize
          (@Fintype.card input.inner.uniformStructure.SigmaA.Decoded inferInstance) ≤
        (input.inner.params.block : ℝ) * scale) :
    PCP.logNatSize
        (@Fintype.card (section18ComposedSigmaA input).Decoded inferInstance) ≤
      (input.outer.params.degLeft : ℝ) * (input.inner.params.block : ℝ) * scale := by
  rw [section18ComposedSigmaA_decoded_card input]
  have hpow := logNatSize_pow_le_max_mul
    (@Fintype.card input.inner.uniformStructure.SigmaA.Decoded inferInstance)
    (Fintype.card input.outerTree.Omega)
  have hOmega :
      Fintype.card input.outerTree.Omega ≤ input.outer.params.degLeft :=
    input.outerTree.omega_card_le_degLeft
  have hOmegaMax :
      Nat.max (Fintype.card input.outerTree.Omega) 1 ≤ input.outer.params.degLeft := by
    exact Nat.max_le.2 ⟨hOmega, Nat.succ_le_of_lt input.outer.params.degLeft_pos⟩
  have hblockScale_nonneg : 0 ≤ (input.inner.params.block : ℝ) * scale :=
    mul_nonneg (by positivity) hscale
  calc
    PCP.logNatSize
        (Fintype.card input.inner.uniformStructure.SigmaA.Decoded ^
          Fintype.card input.outerTree.Omega)
        ≤ ((Nat.max (Fintype.card input.outerTree.Omega) 1 : ℕ) : ℝ) *
            PCP.logNatSize
              (@Fintype.card input.inner.uniformStructure.SigmaA.Decoded inferInstance) := hpow
    _ ≤ ((Nat.max (Fintype.card input.outerTree.Omega) 1 : ℕ) : ℝ) *
          ((input.inner.params.block : ℝ) * scale) := by
        exact mul_le_mul_of_nonneg_left hinner (by positivity)
    _ ≤ (input.outer.params.degLeft : ℝ) * ((input.inner.params.block : ℝ) * scale) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hOmegaMax) hblockScale_nonneg
    _ = (input.outer.params.degLeft : ℝ) * (input.inner.params.block : ℝ) * scale := by
        ring

/--
Restriction of a composed left label `σ_a ∈ Σ_{A,dec} = (Ω_out → Σ_{A_in,dec})`
to its component at the outer label `ξ_out` (paper `σ_a(ξ_out)`): the inner
decoded symbol `p ↦ σ_a(ξ_out, p)`, whose membership in `Σ_{A_in,dec}` is exactly
the function-space decoded condition `σ_a.2 ξ_out`. -/
def section18RestrictSigmaA (input : Section18CompositionInput)
    (sigmaA : (section18ComposedSigmaA input).Decoded) (xi_out : input.outerTree.Omega) :
    input.inner.uniformStructure.SigmaA.Decoded :=
  ⟨fun p => sigmaA.1 (xi_out, p), sigmaA.2 xi_out⟩

/--
The inner tuple slot of the path queried point at tree depth `h` (paper step 8):
the `Fin depth_out` path block of `section18SlotEquiv`.  The composed `sat`
constraint reads the inner evaluation at this slot. -/
def section18PathSlot (input : Section18CompositionInput) (h : Fin input.outer.params.depth) :
    Fin input.inner.tupleArity :=
  (section18SlotEquiv input).symm (Sum.inl (Sum.inr h))

/-- The composed graph's dependent edge type (paper step 4): an outer edge `e_out`
paired with an inner edge of its inner instance `G_in^{⟨left e_out, label e_out⟩}`.
A `reducible` abbreviation so `eval`/`tupleIndex` can destructure `⟨e_out, e_in⟩`. -/
abbrev section18ComposedEdge (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point) : Type :=
  Σ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
    (section18InnerInstance input geom tupleD e_out).Edge

/--
**The composed projection constraint graph** (paper steps 4–8).

* `A = A_out × A_in`, `B = B_out × B_in` (step 4);
* `Edge = Σ e_out, E_in^{I(e_out)}` — the dependent product of an outer edge with
  an inner edge of `G_in^{⟨left e_out, label e_out⟩}` (step 4);
* `Omega = Ω_out × Ω_in`, `label e = ⟨ξ_out, ξ_in⟩` (step 5);
* `proj(⟨a_out,a_in⟩, σ_a, ⟨ξ_out,ξ_in⟩) = proj_{G_in^I}(a_in, σ_a(ξ_out), ξ_in)`
  (step 6);
* `sat(⟨a_out,a_in⟩, σ_a)` — the **tree-SAT** constraint (step 8): there is an `𝕃`-assignment
  `nodeVal` to the inner nodes of `T_{a_out}` such that, for every leaf `ξ_out` and depth `h`, the
  inner evaluation of `a_in` on `σ_a(ξ_out)` at the path slot of depth `h` equals
  `nodeVal` of `ξ_out`'s ancestor at depth `h`.  (The inner reader's `eval`
  already encapsulates the per-`a_in` tuple/Hadamard-position selection, so no
  explicit `tupi` is needed here.) -/
def section18ComposedGraph (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point) :
    ComposableConstraintGraph (section18ComposedSigmaA input)
      input.inner.uniformStructure.SigmaB :=
  let tupleOut := geom.outerTuple input tupleD
  let Gout := (input.outer.instanceOf tupleOut).evalGraph
  { A := Gout.graph.A × input.inner.uniformStructure.A
    B := Gout.graph.B × input.inner.uniformStructure.B
    Edge := section18ComposedEdge input geom tupleD
    Omega := input.outerTree.Omega × input.inner.uniformStructure.Omega
    fintypeA := inferInstance
    fintypeB := inferInstance
    fintypeEdge := by
      classical
      letI := Gout.graph.fintypeEdge
      letI : ∀ e_out : Gout.graph.Edge,
          Fintype (section18InnerInstance input geom tupleD e_out).Edge :=
        fun e_out => (section18InnerInstance input geom tupleD e_out).fintypeEdge
      infer_instance
    fintypeOmega := by
      letI := input.outerTree.omegaFintype
      infer_instance
    decEqA := inferInstance
    decEqB := inferInstance
    left := fun e =>
      ⟨Gout.graph.left e.1, (section18InnerInstance input geom tupleD e.1).left e.2⟩
    right := fun e =>
      ⟨Gout.graph.right e.1, (section18InnerInstance input geom tupleD e.1).right e.2⟩
    sat := fun a sigmaA =>
      ∃ nodeVal : (input.outerTree.treeShape tupleOut a.1).Node →
          input.inner.sourceDomain.Value,
        ∀ (xi_out : input.outerTree.Omega) (h : Fin input.outer.params.depth),
          (section18InnerInstanceAt input geom tupleD a.1 xi_out).eval a.2
              (section18RestrictSigmaA input sigmaA xi_out) (section18PathSlot input h)
            = nodeVal ((input.outerTree.treeShape tupleOut a.1).nodeAt
                (geom.omegaToLeaf tupleOut a.1 xi_out)
                ⟨h.1, by
                  rw [input.outerTree.treeShape_depth_eq tupleOut a.1]
                  exact Nat.lt_succ_of_lt h.2⟩)
    label := fun e =>
      ⟨geom.readerOmega tupleOut (Gout.graph.label e.1),
        (section18InnerInstance input geom tupleD e.1).label e.2⟩
    proj := fun a sigmaA xi =>
      (section18InnerInstanceAt input geom tupleD a.1 xi.1).proj a.2
        (section18RestrictSigmaA input sigmaA xi.1) xi.2 }

/--
The inner tuple slot of the `q`-th vertex queried point of the `e_idx`-th outgoing
edge of `a_out` (paper step 7): the `⟨e_idx, q⟩` cell of the vertex
block of `section18SlotEquiv`.  The composed evaluation reads the inner evaluation
at these `k` slots. -/
def section18VertexSlot (input : Section18CompositionInput)
    (e_idx : Fin input.outer.params.degLeft) (q : Fin input.outer.tupleArity) :
    Fin input.inner.tupleArity :=
  (section18SlotEquiv input).symm (Sum.inl (Sum.inl ⟨e_idx, q⟩))

/--
**The composed evaluation** (paper step 7): `eval_G(e, σ_a)` is the
inner evaluation `eval_{G_in^I}(a_in, σ_a(ξ_out))` truncated to the `k` positions
of the vertex queried points associated with `e_out`.  `e_idx` is `e_out`'s index
among `a_out`'s outgoing edges (recovered by inverting `outEdges`); the value is
carried across `composedValueEquiv` (both source domains are over `𝕃`). -/
def section18ComposedEval (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (e : section18ComposedEdge input geom tupleD)
    (sigmaA : (section18ComposedSigmaA input).Decoded)
    (q : Fin input.outer.tupleArity) : geom.composedDomain.Value :=
  let tupleOut := geom.outerTuple input tupleD
  let Gout := (input.outer.instanceOf tupleOut).evalGraph
  let xi_out := geom.readerOmega tupleOut (Gout.graph.label e.1)
  let e_idx := (geom.outEdges tupleOut (Gout.graph.left e.1)).symm ⟨e.1, rfl⟩
  let a_in := (section18InnerInstance input geom tupleD e.1).left e.2
  geom.composedValueEquiv
    ((section18InnerInstanceAt input geom tupleD (Gout.graph.left e.1) xi_out).eval a_in
      (section18RestrictSigmaA input sigmaA xi_out) (section18VertexSlot input e_idx q))

/--
**The composed tuple index** (paper step 7): the edge `e` is associated
with the tuple `i` of its outer right endpoint `b_out`. -/
def section18ComposedTupleIndex (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (e : section18ComposedEdge input geom tupleD) : Fin input.outer.tupleCount :=
  (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleIndex
    ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1)

/-- Inner list-length count `⌈l_in(δ)⌉₊`. -/
def section18InnerListLen (input : Section18CompositionInput) (δ : ℝ) : ℕ :=
  ⌈input.inner.quality.listMax.bound δ⌉₊

/-- Global δ-only l'_in bound (input-level): ⌈(1/δ)·l_max,in(δ²)⌉₊. -/
def section18ProjLenBoundGlobal (input : Section18CompositionInput) (δ : ℝ) : ℕ :=
  ⌈(1 / δ) * input.inner.quality.listMax.bound (δ ^ (2 : ℕ))⌉₊

/-- `section18ProjLenBoundGlobal` is antitone in δ: as δ grows, `(1/δ)` shrinks and
`inner.listMax.bound (δ²)` shrinks (δ² grows, listMax decreasing), so the ceiling shrinks.
Needed for `section18InnerThreshold'_mono`. -/
theorem section18ProjLenBoundGlobal_antitone (input : Section18CompositionInput) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1) :
    section18ProjLenBoundGlobal input δ₂ ≤ section18ProjLenBoundGlobal input δ₁ := by
  unfold section18ProjLenBoundGlobal
  apply Nat.ceil_mono
  have hδ₂0 : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
  have hinv : (1 : ℝ) / δ₂ ≤ 1 / δ₁ :=
    div_le_div_of_nonneg_left (by norm_num) hδ₁ hle
  have hsq_le : δ₁ ^ (2 : ℕ) ≤ δ₂ ^ (2 : ℕ) := pow_le_pow_left₀ (le_of_lt hδ₁) hle 2
  have hsq1pos : 0 < δ₁ ^ (2 : ℕ) := pow_pos hδ₁ 2
  have hsq2_lt1 : δ₂ ^ (2 : ℕ) < 1 := by
    have : δ₂ ^ (2 : ℕ) ≤ δ₂ := by
      calc δ₂ ^ (2 : ℕ) = δ₂ * δ₂ := by ring
        _ ≤ 1 * δ₂ := by nlinarith [hδ₂0, hδ₂]
        _ = δ₂ := one_mul _
    linarith
  have hsq1_lt1 : δ₁ ^ (2 : ℕ) < 1 := lt_of_le_of_lt hsq_le hsq2_lt1
  have hlm : input.inner.quality.listMax.bound (δ₂ ^ (2 : ℕ))
      ≤ input.inner.quality.listMax.bound (δ₁ ^ (2 : ℕ)) :=
    input.inner.quality.listMax.decreasing hsq1pos hsq_le hsq2_lt1
  have hlm1_nn : 0 ≤ input.inner.quality.listMax.bound (δ₁ ^ (2 : ℕ)) :=
    le_of_lt (input.inner.quality.listMax.positive _ hsq1pos hsq1_lt1)
  have hlm2_nn : 0 ≤ input.inner.quality.listMax.bound (δ₂ ^ (2 : ℕ)) :=
    le_of_lt (input.inner.quality.listMax.positive _ (pow_pos hδ₂0 2) hsq2_lt1)
  calc (1 / δ₂) * input.inner.quality.listMax.bound (δ₂ ^ (2 : ℕ))
      ≤ (1 / δ₁) * input.inner.quality.listMax.bound (δ₁ ^ (2 : ℕ)) :=
        mul_le_mul hinv hlm hlm2_nn (by positivity)

/-- The global projection-list budget `l'_in` is nonempty on the admissible interval.
This is the `l'_in ≥ 1` input needed when the Proposition 17 satisfaction list is padded
into the common §18 target-assignment budget `l_in^*`. -/
theorem section18ProjLenBoundGlobal_pos (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < section18ProjLenBoundGlobal input δ := by
  unfold section18ProjLenBoundGlobal
  apply Nat.ceil_pos.mpr
  have hsq0 : 0 < δ ^ (2 : ℕ) := pow_pos hδ0 2
  have hsq1 : δ ^ (2 : ℕ) < 1 := by
    have hsq_le : δ ^ (2 : ℕ) ≤ δ := by
      calc
        δ ^ (2 : ℕ) = δ * δ := by ring
        _ ≤ 1 * δ := by nlinarith [hδ0, hδ1]
        _ = δ := one_mul δ
    exact lt_of_le_of_lt hsq_le hδ1
  exact mul_pos (one_div_pos.mpr hδ0)
    (input.inner.quality.listMax.positive _ hsq0 hsq1)

/-- **The unscaled, input-only inner threshold `δ_in'`** (paper: "set δ_in
such that l'_in·δ_in ≤ δ"): `δ_in' := δ / (l'_in(δ) + 1)`, where `l'_in(δ) =
section18ProjLenBoundGlobal input δ` is the global (input-only) projection-list length
bound.  Being input-only, the inner list count `section18InnerListLen input δ_in'`, the
outer threshold, the composed `listMax`, and `section18ComposedQuality` all stay input-only,
so they do not depend on `geom`.  Mirror of `section18OuterThreshold`. -/
def section18InnerThreshold' (input : Section18CompositionInput) (δ : ℝ) : ℝ :=
  δ / ((section18ProjLenBoundGlobal input δ : ℝ) + 1)

/-- `δ_in' > 0` on the working range. -/
theorem section18InnerThreshold'_pos (input : Section18CompositionInput) {δ : ℝ}
    (hδ0 : 0 < δ) : 0 < section18InnerThreshold' input δ := by
  unfold section18InnerThreshold'
  have hden : (0 : ℝ) < (section18ProjLenBoundGlobal input δ : ℝ) + 1 := by positivity
  exact div_pos hδ0 hden

/-- `δ_in' < 1` on the working range: `δ_in' = δ/(l'_in+1) ≤ δ < 1`. -/
theorem section18InnerThreshold'_lt_one (input : Section18CompositionInput) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : section18InnerThreshold' input δ < 1 := by
  unfold section18InnerThreshold'
  have hcast : (0 : ℝ) ≤ (section18ProjLenBoundGlobal input δ : ℝ) := Nat.cast_nonneg _
  have hden : (1 : ℝ) ≤ (section18ProjLenBoundGlobal input δ : ℝ) + 1 := by linarith
  have hle : δ / ((section18ProjLenBoundGlobal input δ : ℝ) + 1) ≤ δ :=
    div_le_self (le_of_lt hδ0) hden
  linarith

/-- **The inner reabsorption** (the `l'_in` slice):
`l'_in · δ_in' ≤ δ`.  This holds because `δ_in' = δ/(l'_in+1)`, so
`l'_in · δ/(l'_in+1) = δ · l'_in/(l'_in+1) ≤ δ`.  Inner analogue of
`section18OuterThreshold_absorption`; it gives `habs2` at the separate
inner threshold (paper: "l'_in·δ_in ≤ δ"). -/
theorem section18InnerThreshold'_absorption (input : Section18CompositionInput) {δ : ℝ}
    (hδ0 : 0 < δ) :
    (section18ProjLenBoundGlobal input δ : ℝ) * section18InnerThreshold' input δ ≤ δ := by
  unfold section18InnerThreshold'
  set n : ℝ := (section18ProjLenBoundGlobal input δ : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hden : (0 : ℝ) < n + 1 := by linarith
  have hrw : n * (δ / (n + 1)) = δ * (n / (n + 1)) := by ring
  rw [hrw]
  have hfrac : n / (n + 1) ≤ 1 := by rw [div_le_one hden]; linarith
  calc δ * (n / (n + 1)) ≤ δ * 1 := mul_le_mul_of_nonneg_left hfrac (le_of_lt hδ0)
    _ = δ := mul_one δ

/-- **`δ_in'` is monotone non-decreasing in δ**: numerator grows and the denominator
`l'_in(δ)+1` shrinks (`section18ProjLenBoundGlobal` antitone).  This is the orientation
the inner-keyed `ListBoundProfile.decreasing` needs (compose with `inner.listMax` antitone). -/
theorem section18InnerThreshold'_mono (input : Section18CompositionInput) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1) :
    section18InnerThreshold' input δ₁ ≤ section18InnerThreshold' input δ₂ := by
  unfold section18InnerThreshold'
  have hceil : section18ProjLenBoundGlobal input δ₂ ≤ section18ProjLenBoundGlobal input δ₁ :=
    section18ProjLenBoundGlobal_antitone input hδ₁ hle hδ₂
  have hDle : (section18ProjLenBoundGlobal input δ₂ : ℝ) + 1
      ≤ (section18ProjLenBoundGlobal input δ₁ : ℝ) + 1 := by
    have : (section18ProjLenBoundGlobal input δ₂ : ℝ) ≤ (section18ProjLenBoundGlobal input δ₁ : ℝ) := by
      exact_mod_cast hceil
    linarith
  have hD2 : (0 : ℝ) < (section18ProjLenBoundGlobal input δ₂ : ℝ) + 1 := by positivity
  have hδ₂0 : 0 ≤ δ₂ := le_of_lt (lt_of_lt_of_le hδ₁ hle)
  gcongr

/-- `section18InnerListLen = ⌈inner.listMax.bound δ⌉₊` is antitone in δ (listMax decreasing).
Used by `section18OuterThreshold_mono` (compose with `section18InnerThreshold'_mono`). -/
theorem section18InnerListLen_antitone (input : Section18CompositionInput) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1) :
    section18InnerListLen input δ₂ ≤ section18InnerListLen input δ₁ := by
  unfold section18InnerListLen
  exact Nat.ceil_mono (input.inner.quality.listMax.decreasing hδ₁ hle hδ₂)

/-- **The separate outer confidence threshold `δ_out`** (paper: "We set
`δ_out ≥ δ^{O(1)}` such that `δ_out · l_in · l_in* = O(δ)`").  Concretely
`δ_out := δ / (l_in + 1)`, where `l_in = section18InnerListLen input δ`.  The outer
list-decoder runs at this smaller threshold so that the union over the `l_in` inner
list indices (the `eventProb_exists_le_sum` factor in `section18_VBound`) reabsorbs to
`≤ δ`.  An **input-only** function (no geometry): the `l_in*`/`j0` slice of the paper's
product is already absorbed inside `section18_outerSoundnessStep.choose` (whose
`listDecoding` bound is a single `soundnessConstant · δ_out` over the whole chosen list),
so only the `l_in` slice needs reabsorption here. -/
def section18OuterThreshold (input : Section18CompositionInput) (δ : ℝ) : ℝ :=
  δ / ((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) + 1)

/-- `δ_out > 0` on the working range. -/
theorem section18OuterThreshold_pos (input : Section18CompositionInput) {δ : ℝ}
    (hδ0 : 0 < δ) : 0 < section18OuterThreshold input δ := by
  unfold section18OuterThreshold
  have hden : (0 : ℝ) < (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) + 1 := by positivity
  exact div_pos hδ0 hden

/-- `δ_out < 1` on the working range: `δ_out = δ/(l_in+1) ≤ δ < 1`. -/
theorem section18OuterThreshold_lt_one (input : Section18CompositionInput) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : section18OuterThreshold input δ < 1 := by
  unfold section18OuterThreshold
  have hcast : (0 : ℝ) ≤ (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) := Nat.cast_nonneg _
  have hden : (1 : ℝ) ≤ (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) + 1 := by linarith
  have hle : δ / ((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) + 1) ≤ δ :=
    div_le_self (le_of_lt hδ0) hden
  linarith

/-- **The outer reabsorption** (the `l_in` slice):
`l_in · δ_out ≤ δ`.  This holds because `δ_out = δ/(l_in+1)`, so
`l_in · δ/(l_in+1) = δ · l_in/(l_in+1) ≤ δ`.  This collapses the
`section18_VBound` union-over-`range (section18InnerListLen)` factor to a single `δ`,
so the composed soundness bound is `outerSoundnessConstant · δ`. -/
theorem section18OuterThreshold_absorption (input : Section18CompositionInput) {δ : ℝ}
    (hδ0 : 0 < δ) :
    (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) * section18OuterThreshold input δ ≤ δ := by
  unfold section18OuterThreshold
  set n : ℝ := (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hden : (0 : ℝ) < n + 1 := by linarith
  have hrw : n * (δ / (n + 1)) = δ * (n / (n + 1)) := by ring
  rw [hrw]
  have hfrac : n / (n + 1) ≤ 1 := by
    rw [div_le_one hden]; linarith
  calc δ * (n / (n + 1)) ≤ δ * 1 := by
        exact mul_le_mul_of_nonneg_left hfrac (le_of_lt hδ0)
    _ = δ := mul_one δ

/-- **Exponent-form outer threshold (paper Lemma 18.1).**
The outer confidence `δ_out := δ^{(2e+2)·e + 1}` (exponent form, `e =`
inner list exponent), in place of `δ/(l_in+1)`.  With this, outer
admissibility needs only the `δ_min,out^c` component (no list scale `Kout`), and the
list scale `Kout` enters the soundness constant via the absorption below, not the
field-size floor.  This decouples `Kout` from `|𝔽|` (as needed in the low-degree-test
regime `m·d ≥ |𝔽|^{1−o(1)}`). -/
def section18OuterThresholdExp (input : Section18CompositionInput) (δ : ℝ) : ℝ :=
  δ ^ ((2 * input.inner_list_polynomial.exponent + 2)
        * input.inner_list_polynomial.exponent + 1)

theorem section18OuterThresholdExp_pos (input : Section18CompositionInput) {δ : ℝ}
    (hδ0 : 0 < δ) : 0 < section18OuterThresholdExp input δ :=
  Real.rpow_pos_of_pos hδ0 _

theorem section18OuterThresholdExp_lt_one (input : Section18CompositionInput) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : section18OuterThresholdExp input δ < 1 := by
  unfold section18OuterThresholdExp
  refine Real.rpow_lt_one hδ0.le hδ1 ?_
  have he : 0 ≤ input.inner_list_polynomial.exponent := input.inner_list_polynomial.exponent_nonneg
  nlinarith [sq_nonneg input.inner_list_polynomial.exponent, he]

/--
Paper 18.4's global `l_in^*` upper bound for the satisfaction-step target outer
assignments.  For each projection candidate `j ∈ [l'_in]`, Proposition 17.2 gives at
most `2 / δ_T^(2^depth_out)` node assignments; we use the global product bound and pad
per-`a_out` lists to this common length.
-/
def section18TargetOuterListLen (input : Section18CompositionInput) (δ : ℝ) : ℕ :=
  ⌈(section18ProjLenBoundGlobal input δ : ℝ) *
      (2 / (section18InnerThreshold' input δ) ^ (2 ^ input.outer.params.depth : ℕ))⌉₊

/--
The outer threshold of Proposition 18.2 with the satisfaction-step factor included:
`δ_out := δ / (l_in * l_in^* + 1)`.  This is the threshold required by the
two-index Proposition 18.2 union over both the inner right-list index `i0` and
the target outer assignment index `j0`.
-/
def section18OuterThresholdWithTargets (input : Section18CompositionInput) (δ : ℝ) : ℝ :=
  δ /
    (((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) *
        (section18TargetOuterListLen input δ : ℝ)) + 1)

/-- `δ_out` with the target-assignment factor is positive on the working range. -/
theorem section18OuterThresholdWithTargets_pos (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) : 0 < section18OuterThresholdWithTargets input δ := by
  unfold section18OuterThresholdWithTargets
  have hden : (0 : ℝ) <
      (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) *
          (section18TargetOuterListLen input δ : ℝ) + 1 := by
    positivity
  exact div_pos hδ0 hden

/-- `δ_out` with the target-assignment factor is `< 1` whenever `δ < 1`. -/
theorem section18OuterThresholdWithTargets_lt_one (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    section18OuterThresholdWithTargets input δ < 1 := by
  unfold section18OuterThresholdWithTargets
  have hprod : (0 : ℝ) ≤
      (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) *
        (section18TargetOuterListLen input δ : ℝ) := by
    positivity
  have hden : (1 : ℝ) ≤
      (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) *
          (section18TargetOuterListLen input δ : ℝ) + 1 := by
    linarith
  have hle : δ /
        (((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) *
            (section18TargetOuterListLen input δ : ℝ)) + 1) ≤ δ :=
    div_le_self (le_of_lt hδ0) hden
  linarith

/--
Two-index outer-threshold absorption:
`l_in * l_in^* * δ_out ≤ δ`.  The two-index version of
`section18OuterThreshold_absorption`.
-/
theorem section18OuterThresholdWithTargets_absorption
    (input : Section18CompositionInput) {δ : ℝ} (hδ0 : 0 < δ) :
    ((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) *
        (section18TargetOuterListLen input δ : ℝ)) *
      section18OuterThresholdWithTargets input δ ≤ δ := by
  unfold section18OuterThresholdWithTargets
  set n : ℝ :=
    (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) *
      (section18TargetOuterListLen input δ : ℝ) with hn
  have hn0 : 0 ≤ n := by
    rw [hn]
    positivity
  have hden : (0 : ℝ) < n + 1 := by linarith
  have hrw : n * (δ / (n + 1)) = δ * (n / (n + 1)) := by ring
  rw [hrw]
  have hfrac : n / (n + 1) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  calc δ * (n / (n + 1)) ≤ δ * 1 := by
        exact mul_le_mul_of_nonneg_left hfrac (le_of_lt hδ0)
    _ = δ := mul_one δ

/-- **Exponent-form two-index outer threshold (paper Lemma 18.1 / Prop 18.2).**
`δ_out := δ^{A_T + 1}` where
`A_T = (2e+2)e + (1 + 2e + (2e+2)·2^{depth})` is the target-denominator exponent (matching
`section18_outerThresholdWithTargets_denominator_chain`).  The list-product scale
`Ktarget = lemma181TargetThresholdScale` enters the soundness constant (via the absorption
below), not `δ_out` or the field size.  This is the two-index counterpart of
`section18OuterThresholdExp`, and the threshold the construction uses. -/
def section18OuterThresholdWithTargetsExp (input : Section18CompositionInput) (δ : ℝ) : ℝ :=
  δ ^ (((2 * input.inner_list_polynomial.exponent + 2) * input.inner_list_polynomial.exponent
        + (1 + 2 * input.inner_list_polynomial.exponent
            + (2 * input.inner_list_polynomial.exponent + 2)
              * ((2 ^ input.outer.params.depth : ℕ) : ℝ))) + 1)

theorem section18OuterThresholdWithTargetsExp_pos (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) : 0 < section18OuterThresholdWithTargetsExp input δ :=
  Real.rpow_pos_of_pos hδ0 _

theorem section18OuterThresholdWithTargetsExp_lt_one (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    section18OuterThresholdWithTargetsExp input δ < 1 := by
  unfold section18OuterThresholdWithTargetsExp
  refine Real.rpow_lt_one hδ0.le hδ1 ?_
  have he : 0 ≤ input.inner_list_polynomial.exponent := input.inner_list_polynomial.exponent_nonneg
  have hd : (0 : ℝ) ≤ ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by positivity
  nlinarith [sq_nonneg input.inner_list_polynomial.exponent, he, hd,
    mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * input.inner_list_polynomial.exponent + 2) hd]

/-- **`δ_out` (exponent form) is monotone non-decreasing**: `δ ↦ δ^{A_T+1}` is increasing on
`(0,1)` because the exponent `A_T + 1 ≥ 0`.  This is the orientation
`ListBoundProfile.decreasing` needs for `section18ComposedListMaxWithTargetsExp`. -/
theorem section18OuterThresholdWithTargetsExp_mono
    (input : Section18CompositionInput) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    section18OuterThresholdWithTargetsExp input δ₁
      ≤ section18OuterThresholdWithTargetsExp input δ₂ := by
  unfold section18OuterThresholdWithTargetsExp
  have he : 0 ≤ input.inner_list_polynomial.exponent :=
    input.inner_list_polynomial.exponent_nonneg
  have hd : (0 : ℝ) ≤ ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by positivity
  have hexp : (0 : ℝ) ≤
      (((2 * input.inner_list_polynomial.exponent + 2) * input.inner_list_polynomial.exponent
          + (1 + 2 * input.inner_list_polynomial.exponent
              + (2 * input.inner_list_polynomial.exponent + 2)
                * ((2 ^ input.outer.params.depth : ℕ) : ℝ))) + 1) := by
    nlinarith [sq_nonneg input.inner_list_polynomial.exponent, he, hd,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * input.inner_list_polynomial.exponent + 2) hd]
  exact Real.rpow_le_rpow hδ₁.le hle hexp

/-- **Inverse-error-scale of the exponent-form threshold.**  Since `δ_out = δ^E`,
`1/δ_out = (1/δ)^E = X^E` directly, with no list-length bound needed.  For the exponent-form
threshold this plays the role of `section18_outerThresholdWithTargets_denominator_chain`. -/
theorem section18OuterThresholdWithTargetsExp_inverseErrorScale
    (input : Section18CompositionInput) {δ : ℝ} (hδ0 : 0 < δ) :
    PCP.inverseErrorScale (section18OuterThresholdWithTargetsExp input δ)
      = Real.rpow (PCP.inverseErrorScale δ)
          (((2 * input.inner_list_polynomial.exponent + 2)
              * input.inner_list_polynomial.exponent
            + (1 + 2 * input.inner_list_polynomial.exponent
                + (2 * input.inner_list_polynomial.exponent + 2)
                  * ((2 ^ input.outer.params.depth : ℕ) : ℝ))) + 1) := by
  unfold section18OuterThresholdWithTargetsExp PCP.inverseErrorScale
  rw [one_div, one_div]
  exact (Real.inv_rpow hδ0.le _).symm

/-- The target-assignment list length `l_in^*` is antitone in `δ`.  As the
ambient confidence grows, both the global projection-list bound and
`1 / δ_in'^(2^depth)` shrink. -/
theorem section18TargetOuterListLen_antitone
    (input : Section18CompositionInput) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1) :
    section18TargetOuterListLen input δ₂ ≤ section18TargetOuterListLen input δ₁ := by
  unfold section18TargetOuterListLen
  apply Nat.ceil_mono
  have hproj :
      (section18ProjLenBoundGlobal input δ₂ : ℝ)
        ≤ (section18ProjLenBoundGlobal input δ₁ : ℝ) := by
    exact_mod_cast section18ProjLenBoundGlobal_antitone input hδ₁ hle hδ₂
  have hdin_mono :
      section18InnerThreshold' input δ₁ ≤ section18InnerThreshold' input δ₂ :=
    section18InnerThreshold'_mono input hδ₁ hle hδ₂
  have hdin₁0 : 0 < section18InnerThreshold' input δ₁ :=
    section18InnerThreshold'_pos input hδ₁
  have hpow_le :
      (section18InnerThreshold' input δ₁) ^ (2 ^ input.outer.params.depth : ℕ)
        ≤ (section18InnerThreshold' input δ₂) ^ (2 ^ input.outer.params.depth : ℕ) :=
    pow_le_pow_left₀ (le_of_lt hdin₁0) hdin_mono _
  have hpow₁0 :
      0 < (section18InnerThreshold' input δ₁) ^ (2 ^ input.outer.params.depth : ℕ) :=
    pow_pos hdin₁0 _
  have hpow₂0 :
      0 < (section18InnerThreshold' input δ₂) ^ (2 ^ input.outer.params.depth : ℕ) :=
    pow_pos (lt_of_lt_of_le hdin₁0 hdin_mono) _
  have hfactor :
      2 / (section18InnerThreshold' input δ₂) ^ (2 ^ input.outer.params.depth : ℕ)
        ≤ 2 / (section18InnerThreshold' input δ₁) ^ (2 ^ input.outer.params.depth : ℕ) := by
    have hinv :
        ((section18InnerThreshold' input δ₂) ^ (2 ^ input.outer.params.depth : ℕ))⁻¹
          ≤ ((section18InnerThreshold' input δ₁) ^
              (2 ^ input.outer.params.depth : ℕ))⁻¹ :=
      (inv_le_inv₀ hpow₂0 hpow₁0).2 hpow_le
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hfactor_nonneg :
      0 ≤ 2 / (section18InnerThreshold' input δ₂) ^
          (2 ^ input.outer.params.depth : ℕ) := by
    exact div_nonneg (by norm_num) (le_of_lt hpow₂0)
  exact mul_le_mul hproj hfactor hfactor_nonneg (Nat.cast_nonneg _)

/-- The Tree-Path satisfaction-step list bound fits inside the global §18 target budget.
Since `l_in^* = ceil(l'_in · 2/δ_T^(2^depth))` and `l'_in ≥ 1`, one per-projection
Proposition 17 list of size `≤ 2/δ_T^(2^depth)` can be indexed by
`List.range (section18TargetOuterListLen input δ)`. -/
theorem section18_treePathListMax_le_targetOuterListLen
    (input : Section18CompositionInput) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    2 / (section18InnerThreshold' input δ) ^ (2 ^ input.outer.params.depth : ℕ)
      ≤ (section18TargetOuterListLen input δ : ℝ) := by
  set din : ℝ := section18InnerThreshold' input δ with hdin
  set L : ℕ := section18ProjLenBoundGlobal input δ with hL
  have hLpos_nat : 0 < L := by
    rw [hL]
    exact section18ProjLenBoundGlobal_pos input hδ0 hδ1
  have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by
    have hnat : 1 ≤ L := Nat.succ_le_of_lt hLpos_nat
    exact_mod_cast hnat
  have hdin0 : 0 < din := by
    rw [hdin]
    exact section18InnerThreshold'_pos input hδ0
  have hpow0 : 0 < din ^ (2 ^ input.outer.params.depth : ℕ) :=
    pow_pos hdin0 _
  have hfactor_nonneg :
      0 ≤ 2 / din ^ (2 ^ input.outer.params.depth : ℕ) :=
    div_nonneg (by norm_num) (le_of_lt hpow0)
  have hfactor_le_product :
      2 / din ^ (2 ^ input.outer.params.depth : ℕ)
        ≤ (L : ℝ) * (2 / din ^ (2 ^ input.outer.params.depth : ℕ)) := by
    calc
      2 / din ^ (2 ^ input.outer.params.depth : ℕ)
          = (1 : ℝ) * (2 / din ^ (2 ^ input.outer.params.depth : ℕ)) := by ring
      _ ≤ (L : ℝ) * (2 / din ^ (2 ^ input.outer.params.depth : ℕ)) :=
          mul_le_mul_of_nonneg_right hLge1 hfactor_nonneg
  have hceil :
      (L : ℝ) * (2 / din ^ (2 ^ input.outer.params.depth : ℕ))
        ≤ (section18TargetOuterListLen input δ : ℝ) := by
    unfold section18TargetOuterListLen
    rw [← hL, ← hdin]
    exact Nat.le_ceil _
  exact le_trans hfactor_le_product hceil

/-- If Proposition 17 returns a real-valued list-size bound for the Hadamard Tree-Path
game at the §18 inner threshold, then the extracted assignment list is small enough to
be addressed by the global target index `j0 ∈ [l_in^*]`. -/
theorem section18_satisfactionAssignments_length_le_targetOuterListLen
    (input : Section18CompositionInput)
    (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point)
    (a : (input.outer.instanceOf tuple).evalGraph.graph.A)
    (K V : Type) [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {assignments : List (input.hadamardGameAt tuple a K V).NodeAssignment}
    (hlen :
      (assignments.length : ℝ)
        ≤ (input.hadamardGameAt tuple a K V).listMax
            (section18InnerThreshold' input δ)) :
    assignments.length ≤ section18TargetOuterListLen input δ := by
  have htree :
      (input.hadamardGameAt tuple a K V).listMax (section18InnerThreshold' input δ)
        = 2 / (section18InnerThreshold' input δ) ^
            (2 ^ input.outer.params.depth : ℕ) := by
    unfold Section18CompositionInput.hadamardGameAt
    rw [hadamardTreePathGame_listMax]
    rw [input.outerTree.treeShape_depth_eq tuple a]
  have hreal :
      (assignments.length : ℝ)
        ≤ (section18TargetOuterListLen input δ : ℝ) := by
    calc
      (assignments.length : ℝ)
          ≤ (input.hadamardGameAt tuple a K V).listMax
              (section18InnerThreshold' input δ) := hlen
      _ = 2 / (section18InnerThreshold' input δ) ^
              (2 ^ input.outer.params.depth : ℕ) := htree
      _ ≤ (section18TargetOuterListLen input δ : ℝ) :=
          section18_treePathListMax_le_targetOuterListLen input hδ0 hδ1
  exact_mod_cast hreal

/-- Proposition 17 list extraction, specialized to the §18 target-list budget.  This is
the form used to build the target outer assignments: the same assignments supplied by
`section18_satisfactionStep` are returned with a natural bound
`assignments.length ≤ section18TargetOuterListLen input δ`, so they can be flattened into
the target assignment family `CAoutOf : ℕ → ...`. -/
theorem section18_satisfactionStep_targetBounded
    (input : Section18CompositionInput)
    (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point)
    (a : (input.outer.instanceOf tuple).evalGraph.graph.A)
    (K V : Type) [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδT :
      (input.hadamardGameAt tuple a K V).deltaMin
        ≤ section18InnerThreshold' input δ)
    (T : (input.hadamardGameAt tuple a K V).TreeStrategy)
    (P : (input.hadamardGameAt tuple a K V).PathStrategy) :
    ∃ assignments : List (input.hadamardGameAt tuple a K V).NodeAssignment,
      assignments.length ≤ section18TargetOuterListLen input δ ∧
        (input.hadamardGameAt tuple a K V).unexplainedAcceptProbability
          T P assignments < section18InnerThreshold' input δ := by
  obtain ⟨assignments, hlen, hunexplained⟩ :=
    section18_satisfactionStep input tuple a K V hδT
      (section18InnerThreshold'_lt_one input hδ0 hδ1) T P
  exact ⟨assignments,
    section18_satisfactionAssignments_length_le_targetOuterListLen
      input tuple a K V hδ0 hδ1 hlen,
    hunexplained⟩

/-- `δ_out = δ/(l_in·l_in^*+1)` is monotone nondecreasing in the ambient
confidence `δ`.  This is the orientation needed by the outer list-size profile
in the target-indexed composed list bound. -/
theorem section18OuterThresholdWithTargets_mono
    (input : Section18CompositionInput) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1) :
    section18OuterThresholdWithTargets input δ₁
      ≤ section18OuterThresholdWithTargets input δ₂ := by
  unfold section18OuterThresholdWithTargets
  have hδ₂0 : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
  have hin'mono : section18InnerThreshold' input δ₁ ≤ section18InnerThreshold' input δ₂ :=
    section18InnerThreshold'_mono input hδ₁ hle hδ₂
  have hin'1pos : 0 < section18InnerThreshold' input δ₁ :=
    section18InnerThreshold'_pos input hδ₁
  have hin'2lt1 : section18InnerThreshold' input δ₂ < 1 :=
    section18InnerThreshold'_lt_one input hδ₂0 hδ₂
  have hL : (section18InnerListLen input (section18InnerThreshold' input δ₂) : ℝ)
      ≤ (section18InnerListLen input (section18InnerThreshold' input δ₁) : ℝ) := by
    exact_mod_cast section18InnerListLen_antitone input hin'1pos hin'mono hin'2lt1
  have hJ : (section18TargetOuterListLen input δ₂ : ℝ)
      ≤ (section18TargetOuterListLen input δ₁ : ℝ) := by
    exact_mod_cast section18TargetOuterListLen_antitone input hδ₁ hle hδ₂
  have hDle :
      (section18InnerListLen input (section18InnerThreshold' input δ₂) : ℝ) *
          (section18TargetOuterListLen input δ₂ : ℝ) + 1
        ≤
      (section18InnerListLen input (section18InnerThreshold' input δ₁) : ℝ) *
          (section18TargetOuterListLen input δ₁ : ℝ) + 1 := by
    have hprod :
        (section18InnerListLen input (section18InnerThreshold' input δ₂) : ℝ) *
            (section18TargetOuterListLen input δ₂ : ℝ)
          ≤
        (section18InnerListLen input (section18InnerThreshold' input δ₁) : ℝ) *
            (section18TargetOuterListLen input δ₁ : ℝ) :=
      mul_le_mul hL hJ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hD2 : (0 : ℝ) <
      (section18InnerListLen input (section18InnerThreshold' input δ₂) : ℝ) *
          (section18TargetOuterListLen input δ₂ : ℝ) + 1 := by
    positivity
  gcongr

/-- **`δ_out` is monotone non-decreasing** (paper "δ_out ≥ δ^{O(1)}", increasing in δ):
as `δ` grows the numerator grows and the denominator `⌈l_in(δ)⌉₊ + 1` shrinks (since
`l_in` is decreasing).  This is the orientation `ListBoundProfile.decreasing` needs to
enlarge `section18ComposedListMax` to evaluate the outer factor at `δ_out`. -/
theorem section18OuterThreshold_mono (input : Section18CompositionInput) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) (hδ₂ : δ₂ < 1) :
    section18OuterThreshold input δ₁ ≤ section18OuterThreshold input δ₂ := by
  unfold section18OuterThreshold
  have hδ₂0 : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
  -- δ_in' monotone, then l_in antitone ⇒ l_in(δ_in'(δ₂)) ≤ l_in(δ_in'(δ₁)).
  have hin'mono : section18InnerThreshold' input δ₁ ≤ section18InnerThreshold' input δ₂ :=
    section18InnerThreshold'_mono input hδ₁ hle hδ₂
  have hin'1pos : 0 < section18InnerThreshold' input δ₁ := section18InnerThreshold'_pos input hδ₁
  have hin'2lt1 : section18InnerThreshold' input δ₂ < 1 := section18InnerThreshold'_lt_one input hδ₂0 hδ₂
  have hceil : section18InnerListLen input (section18InnerThreshold' input δ₂)
      ≤ section18InnerListLen input (section18InnerThreshold' input δ₁) :=
    section18InnerListLen_antitone input hin'1pos hin'mono hin'2lt1
  have hDle : (section18InnerListLen input (section18InnerThreshold' input δ₂) : ℝ) + 1
      ≤ (section18InnerListLen input (section18InnerThreshold' input δ₁) : ℝ) + 1 := by
    have : (section18InnerListLen input (section18InnerThreshold' input δ₂) : ℝ)
        ≤ (section18InnerListLen input (section18InnerThreshold' input δ₁) : ℝ) := by exact_mod_cast hceil
    linarith
  have hD2 : (0 : ℝ) < (section18InnerListLen input (section18InnerThreshold' input δ₂) : ℝ) + 1 := by positivity
  gcongr

/-- The enlarged composed list-size profile `δ ↦ (l_in(δ_in') + 1) · l_out(δ_out)`, with the
inner factor at `section18InnerThreshold'` and the outer factor at `section18OuterThreshold`. -/
def section18ComposedListMax' (input : Section18CompositionInput) : ListBoundProfile where
  bound := fun δ =>
    (input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1)
      * input.outer.quality.listMax.bound (section18OuterThreshold input δ)
  positive := by
    intro δ hδ0 hδ1
    have hθ0 : 0 < section18OuterThreshold input δ := section18OuterThreshold_pos input hδ0
    have hθ1 : section18OuterThreshold input δ < 1 :=
      section18OuterThreshold_lt_one input hδ0 hδ1
    have hin'0 : 0 < section18InnerThreshold' input δ := section18InnerThreshold'_pos input hδ0
    have hin'1 : section18InnerThreshold' input δ < 1 := section18InnerThreshold'_lt_one input hδ0 hδ1
    have hin : 0 < input.inner.quality.listMax.bound (section18InnerThreshold' input δ) :=
      input.inner.quality.listMax.positive _ hin'0 hin'1
    have hout : 0 < input.outer.quality.listMax.bound (section18OuterThreshold input δ) :=
      input.outer.quality.listMax.positive _ hθ0 hθ1
    have h1 : 0 < input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1 := by linarith
    exact mul_pos h1 hout
  decreasing := by
    intro δ₁ δ₂ hδ₁ hle hδ₂
    have hδ₂pos : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
    -- inner factor at δ_in': δ_in' monotone, listMax decreasing ⇒ l_in(δ_in'(δ₂)) ≤ l_in(δ_in'(δ₁)).
    have hin'mono : section18InnerThreshold' input δ₁ ≤ section18InnerThreshold' input δ₂ :=
      section18InnerThreshold'_mono input hδ₁ hle hδ₂
    have hin'1pos : 0 < section18InnerThreshold' input δ₁ := section18InnerThreshold'_pos input hδ₁
    have hin'2lt1 : section18InnerThreshold' input δ₂ < 1 := section18InnerThreshold'_lt_one input hδ₂pos hδ₂
    have hin'1lt1 : section18InnerThreshold' input δ₁ < 1 :=
      section18InnerThreshold'_lt_one input hδ₁ (lt_of_le_of_lt hle hδ₂)
    have hin : input.inner.quality.listMax.bound (section18InnerThreshold' input δ₂)
        ≤ input.inner.quality.listMax.bound (section18InnerThreshold' input δ₁) :=
      input.inner.quality.listMax.decreasing hin'1pos hin'mono hin'2lt1
    have hθmono : section18OuterThreshold input δ₁ ≤ section18OuterThreshold input δ₂ :=
      section18OuterThreshold_mono input hδ₁ hle hδ₂
    have hθ₁0 : 0 < section18OuterThreshold input δ₁ := section18OuterThreshold_pos input hδ₁
    have hθ₂1 : section18OuterThreshold input δ₂ < 1 :=
      section18OuterThreshold_lt_one input hδ₂pos hδ₂
    have hout : input.outer.quality.listMax.bound (section18OuterThreshold input δ₂)
        ≤ input.outer.quality.listMax.bound (section18OuterThreshold input δ₁) :=
      input.outer.quality.listMax.decreasing hθ₁0 hθmono hθ₂1
    have hθ₂0 : 0 < section18OuterThreshold input δ₂ := section18OuterThreshold_pos input hδ₂pos
    have hout2pos : 0 < input.outer.quality.listMax.bound (section18OuterThreshold input δ₂) :=
      input.outer.quality.listMax.positive _ hθ₂0 hθ₂1
    have hin1pos : 0 < input.inner.quality.listMax.bound (section18InnerThreshold' input δ₁) :=
      input.inner.quality.listMax.positive _ hin'1pos hin'1lt1
    have hL : input.inner.quality.listMax.bound (section18InnerThreshold' input δ₂) + 1
        ≤ input.inner.quality.listMax.bound (section18InnerThreshold' input δ₁) + 1 := by linarith
    exact mul_le_mul hL hout (le_of_lt hout2pos) (by linarith)

/-- Raw list-size bound for the two-index Section 18 message list:
`(l_in(δ_in') + 1) · l_out(δ/(l_in·l_in^*+1))`. -/
def section18ComposedListMaxWithTargetsBound
    (input : Section18CompositionInput) (δ : ℝ) : ℝ :=
  (input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1)
    * input.outer.quality.listMax.bound (section18OuterThresholdWithTargets input δ)

/-- The composed list-size profile for the two-index
Proposition 18.2/18.4 soundness proof:
`(l_in(δ_in') + 1) · l_out(δ/(l_in·l_in^*+1))`. -/
def section18ComposedListMaxWithTargets (input : Section18CompositionInput) :
    ListBoundProfile where
  bound := section18ComposedListMaxWithTargetsBound input
  positive := by
    intro δ hδ0 hδ1
    unfold section18ComposedListMaxWithTargetsBound
    have hθ0 : 0 < section18OuterThresholdWithTargets input δ :=
      section18OuterThresholdWithTargets_pos input hδ0
    have hθ1 : section18OuterThresholdWithTargets input δ < 1 :=
      section18OuterThresholdWithTargets_lt_one input hδ0 hδ1
    have hin'0 : 0 < section18InnerThreshold' input δ :=
      section18InnerThreshold'_pos input hδ0
    have hin'1 : section18InnerThreshold' input δ < 1 :=
      section18InnerThreshold'_lt_one input hδ0 hδ1
    have hin : 0 < input.inner.quality.listMax.bound (section18InnerThreshold' input δ) :=
      input.inner.quality.listMax.positive _ hin'0 hin'1
    have hout : 0 < input.outer.quality.listMax.bound
        (section18OuterThresholdWithTargets input δ) :=
      input.outer.quality.listMax.positive _ hθ0 hθ1
    have h1 : 0 < input.inner.quality.listMax.bound
        (section18InnerThreshold' input δ) + 1 := by
      linarith
    exact mul_pos h1 hout
  decreasing := by
    intro δ₁ δ₂ hδ₁ hle hδ₂
    unfold section18ComposedListMaxWithTargetsBound
    have hδ₂pos : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
    have hin'mono : section18InnerThreshold' input δ₁ ≤ section18InnerThreshold' input δ₂ :=
      section18InnerThreshold'_mono input hδ₁ hle hδ₂
    have hin'1pos : 0 < section18InnerThreshold' input δ₁ :=
      section18InnerThreshold'_pos input hδ₁
    have hin'2lt1 : section18InnerThreshold' input δ₂ < 1 :=
      section18InnerThreshold'_lt_one input hδ₂pos hδ₂
    have hin'1lt1 : section18InnerThreshold' input δ₁ < 1 :=
      section18InnerThreshold'_lt_one input hδ₁ (lt_of_le_of_lt hle hδ₂)
    have hin : input.inner.quality.listMax.bound (section18InnerThreshold' input δ₂)
        ≤ input.inner.quality.listMax.bound (section18InnerThreshold' input δ₁) :=
      input.inner.quality.listMax.decreasing hin'1pos hin'mono hin'2lt1
    have hθmono :
        section18OuterThresholdWithTargets input δ₁
          ≤ section18OuterThresholdWithTargets input δ₂ :=
      section18OuterThresholdWithTargets_mono input hδ₁ hle hδ₂
    have hθ₁0 : 0 < section18OuterThresholdWithTargets input δ₁ :=
      section18OuterThresholdWithTargets_pos input hδ₁
    have hθ₂0 : 0 < section18OuterThresholdWithTargets input δ₂ :=
      section18OuterThresholdWithTargets_pos input hδ₂pos
    have hθ₂1 : section18OuterThresholdWithTargets input δ₂ < 1 :=
      section18OuterThresholdWithTargets_lt_one input hδ₂pos hδ₂
    have hout : input.outer.quality.listMax.bound (section18OuterThresholdWithTargets input δ₂)
        ≤ input.outer.quality.listMax.bound (section18OuterThresholdWithTargets input δ₁) :=
      input.outer.quality.listMax.decreasing hθ₁0 hθmono hθ₂1
    have hout2pos : 0 < input.outer.quality.listMax.bound
        (section18OuterThresholdWithTargets input δ₂) :=
      input.outer.quality.listMax.positive _ hθ₂0 hθ₂1
    have hin1pos : 0 < input.inner.quality.listMax.bound
        (section18InnerThreshold' input δ₁) :=
      input.inner.quality.listMax.positive _ hin'1pos hin'1lt1
    have hL : input.inner.quality.listMax.bound (section18InnerThreshold' input δ₂) + 1
        ≤ input.inner.quality.listMax.bound (section18InnerThreshold' input δ₁) + 1 := by
      linarith
    exact mul_le_mul hL hout (le_of_lt hout2pos) (by linarith)

/-- The exponent-form composed list-size bound (the value of
`section18ComposedListMaxWithTargetsExp.bound`): the inner factor at `δ_in'`, the
outer factor at the exponent-form threshold `δ_out = δ^{A_T+1}`.  Same shape as
`section18ComposedListMaxWithTargetsBound`, but with the list scale `Ktarget`
relocated out of the threshold (it lands in the soundness constant instead). -/
def section18ComposedListMaxWithTargetsExpBound
    (input : Section18CompositionInput) (δ : ℝ) : ℝ :=
  (input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1)
    * input.outer.quality.listMax.bound (section18OuterThresholdWithTargetsExp input δ)

/-- The exponent-form composed list-size profile for the two-index soundness proof:
`(l_in(δ_in') + 1) · l_out(δ^{A_T+1})`.  Exponent-threshold analogue of
`section18ComposedListMaxWithTargets`. -/
def section18ComposedListMaxWithTargetsExp (input : Section18CompositionInput) :
    ListBoundProfile where
  bound := section18ComposedListMaxWithTargetsExpBound input
  positive := by
    intro δ hδ0 hδ1
    unfold section18ComposedListMaxWithTargetsExpBound
    have hθ0 : 0 < section18OuterThresholdWithTargetsExp input δ :=
      section18OuterThresholdWithTargetsExp_pos input hδ0
    have hθ1 : section18OuterThresholdWithTargetsExp input δ < 1 :=
      section18OuterThresholdWithTargetsExp_lt_one input hδ0 hδ1
    have hin'0 : 0 < section18InnerThreshold' input δ :=
      section18InnerThreshold'_pos input hδ0
    have hin'1 : section18InnerThreshold' input δ < 1 :=
      section18InnerThreshold'_lt_one input hδ0 hδ1
    have hin : 0 < input.inner.quality.listMax.bound (section18InnerThreshold' input δ) :=
      input.inner.quality.listMax.positive _ hin'0 hin'1
    have hout : 0 < input.outer.quality.listMax.bound
        (section18OuterThresholdWithTargetsExp input δ) :=
      input.outer.quality.listMax.positive _ hθ0 hθ1
    have h1 : 0 < input.inner.quality.listMax.bound
        (section18InnerThreshold' input δ) + 1 := by
      linarith
    exact mul_pos h1 hout
  decreasing := by
    intro δ₁ δ₂ hδ₁ hle hδ₂
    unfold section18ComposedListMaxWithTargetsExpBound
    have hδ₂pos : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
    have hin'mono : section18InnerThreshold' input δ₁ ≤ section18InnerThreshold' input δ₂ :=
      section18InnerThreshold'_mono input hδ₁ hle hδ₂
    have hin'1pos : 0 < section18InnerThreshold' input δ₁ :=
      section18InnerThreshold'_pos input hδ₁
    have hin'2lt1 : section18InnerThreshold' input δ₂ < 1 :=
      section18InnerThreshold'_lt_one input hδ₂pos hδ₂
    have hin'1lt1 : section18InnerThreshold' input δ₁ < 1 :=
      section18InnerThreshold'_lt_one input hδ₁ (lt_of_le_of_lt hle hδ₂)
    have hin : input.inner.quality.listMax.bound (section18InnerThreshold' input δ₂)
        ≤ input.inner.quality.listMax.bound (section18InnerThreshold' input δ₁) :=
      input.inner.quality.listMax.decreasing hin'1pos hin'mono hin'2lt1
    have hθmono :
        section18OuterThresholdWithTargetsExp input δ₁
          ≤ section18OuterThresholdWithTargetsExp input δ₂ :=
      section18OuterThresholdWithTargetsExp_mono input hδ₁ hle
    have hθ₁0 : 0 < section18OuterThresholdWithTargetsExp input δ₁ :=
      section18OuterThresholdWithTargetsExp_pos input hδ₁
    have hθ₂0 : 0 < section18OuterThresholdWithTargetsExp input δ₂ :=
      section18OuterThresholdWithTargetsExp_pos input hδ₂pos
    have hθ₂1 : section18OuterThresholdWithTargetsExp input δ₂ < 1 :=
      section18OuterThresholdWithTargetsExp_lt_one input hδ₂pos hδ₂
    have hout : input.outer.quality.listMax.bound
          (section18OuterThresholdWithTargetsExp input δ₂)
        ≤ input.outer.quality.listMax.bound
          (section18OuterThresholdWithTargetsExp input δ₁) :=
      input.outer.quality.listMax.decreasing hθ₁0 hθmono hθ₂1
    have hout2pos : 0 < input.outer.quality.listMax.bound
        (section18OuterThresholdWithTargetsExp input δ₂) :=
      input.outer.quality.listMax.positive _ hθ₂0 hθ₂1
    have hin1pos : 0 < input.inner.quality.listMax.bound
        (section18InnerThreshold' input δ₁) :=
      input.inner.quality.listMax.positive _ hin'1pos hin'1lt1
    have hL : input.inner.quality.listMax.bound (section18InnerThreshold' input δ₂) + 1
        ≤ input.inner.quality.listMax.bound (section18InnerThreshold' input δ₁) + 1 := by
      linarith
    exact mul_le_mul hL hout (le_of_lt hout2pos) (by linarith)

/-- Inverse of the unscaled inner threshold: `1/δ_in' ≤ (c_in + 2)·(1/δ)^(2·e_in + 2)` for
`0 < δ < 1`, where `c_in`, `e_in` are the constant and exponent of the inner polynomial list
bound. -/
theorem section18InnerThreshold'_inv_le (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    PCP.inverseErrorScale (section18InnerThreshold' input δ)
      ≤ (input.inner_list_polynomial.constant + 2)
        * Real.rpow (PCP.inverseErrorScale δ)
            (2 * input.inner_list_polynomial.exponent + 2) := by
  set X : ℝ := PCP.inverseErrorScale δ with hXdef
  set cin := input.inner_list_polynomial.constant with hcin
  set ein := input.inner_list_polynomial.exponent with hein
  have hXpos : 0 < X := by rw [hXdef]; unfold PCP.inverseErrorScale; exact div_pos one_pos hδ0
  have hX1 : 1 ≤ X := by
    rw [hXdef]; unfold PCP.inverseErrorScale; rw [le_div_iff₀ hδ0]; linarith
  have hcin_pos : 0 < cin := input.inner_list_polynomial.constant_pos
  have hein_nn : 0 ≤ ein := input.inner_list_polynomial.exponent_nonneg
  have hδsq0 : 0 < δ ^ (2 : ℕ) := pow_pos hδ0 2
  have hδsq1 : δ ^ (2 : ℕ) < 1 := by
    have : δ ^ (2 : ℕ) ≤ δ := by
      calc δ ^ (2 : ℕ) = δ * δ := by ring
        _ ≤ 1 * δ := by nlinarith [hδ0, hδ1]
        _ = δ := one_mul _
    linarith
  -- inverseErrorScale(δ²) = X²
  have hinvsq : PCP.inverseErrorScale (δ ^ (2 : ℕ)) = X ^ (2 : ℕ) := by
    rw [hXdef]; unfold PCP.inverseErrorScale; rw [one_div, one_div]
    rw [← inv_pow]
  -- inner.listMax.bound(δ²) ≤ cin·(X²)^ein = cin·X^(2ein)
  have hbin_sq : input.inner.quality.listMax.bound (δ ^ (2 : ℕ))
      ≤ cin * Real.rpow (X ^ (2 : ℕ)) ein := by
    have := input.inner_list_polynomial.bound (δ ^ (2 : ℕ)) hδsq0 hδsq1
    rw [hcin, hein, ← hinvsq]; exact this
  have hXsq_eq : Real.rpow (X ^ (2 : ℕ)) ein = Real.rpow X (2 * ein) := by
    have h1 : (X ^ (2 : ℕ) : ℝ) = Real.rpow X (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num]; exact (Real.rpow_natCast X 2).symm
    rw [h1]
    exact (Real.rpow_mul (le_of_lt hXpos) 2 ein).symm
  rw [hXsq_eq] at hbin_sq
  -- l'_in(δ) = ⌈(1/δ)·inner.listMax.bound(δ²)⌉₊ ≤ (1/δ)·bound + 1 = X·bound + 1
  set lglob : ℕ := section18ProjLenBoundGlobal input δ with hlglob
  have hlglob_le : (lglob : ℝ) ≤ (1 / δ) * input.inner.quality.listMax.bound (δ ^ (2 : ℕ)) + 1 := by
    rw [hlglob]; unfold section18ProjLenBoundGlobal
    have harg_nn : 0 ≤ (1 / δ) * input.inner.quality.listMax.bound (δ ^ (2 : ℕ)) :=
      mul_nonneg (by positivity) (le_of_lt (input.inner.quality.listMax.positive _ hδsq0 hδsq1))
    exact le_of_lt (Nat.ceil_lt_add_one harg_nn)
  have hinvδ : (1 : ℝ) / δ = X := by rw [hXdef]; rfl
  rw [hinvδ] at hlglob_le
  -- l'_in ≤ X·(cin·X^(2ein)) + 1 = cin·X^(2ein+1) + 1
  have hXmul1 : Real.rpow X (2 * ein + 1) = Real.rpow X (2 * ein) * X := by
    have h := Real.rpow_add hXpos (2 * ein) 1
    rw [Real.rpow_one] at h
    exact h
  have hlglob_le2 : (lglob : ℝ) ≤ cin * Real.rpow X (2 * ein + 1) + 1 := by
    have h1 : X * input.inner.quality.listMax.bound (δ ^ (2 : ℕ)) ≤ X * (cin * Real.rpow X (2 * ein)) :=
      mul_le_mul_of_nonneg_left hbin_sq (le_of_lt hXpos)
    have h2 : X * (cin * Real.rpow X (2 * ein)) = cin * Real.rpow X (2 * ein + 1) := by
      rw [hXmul1]; ring
    linarith [h1, h2 ▸ h1]
  -- 1/δ_in' = (lglob+1)·X
  have hinvθ : PCP.inverseErrorScale (section18InnerThreshold' input δ) = ((lglob : ℝ) + 1) * X := by
    unfold PCP.inverseErrorScale section18InnerThreshold'
    rw [hXdef, hlglob]
    unfold PCP.inverseErrorScale
    field_simp
  rw [hinvθ]
  -- (lglob+1) ≤ cin·X^(2ein+1) + 2 ≤ (cin+2)·X^(2ein+1), using X^(2ein+1) ≥ 1
  have hXr_ge1_1 : (1 : ℝ) ≤ Real.rpow X (2 * ein + 1) :=
    Real.one_le_rpow hX1 (by linarith)
  have hlglob1 : (lglob : ℝ) + 1 ≤ (cin + 2) * Real.rpow X (2 * ein + 1) := by
    have h1 : (lglob : ℝ) + 1 ≤ cin * Real.rpow X (2 * ein + 1) + 2 := by linarith
    have h2 : cin * Real.rpow X (2 * ein + 1) + 2
        ≤ cin * Real.rpow X (2 * ein + 1) + 2 * Real.rpow X (2 * ein + 1) := by
      nlinarith [hXr_ge1_1]
    have h3 : cin * Real.rpow X (2 * ein + 1) + 2 * Real.rpow X (2 * ein + 1)
        = (cin + 2) * Real.rpow X (2 * ein + 1) := by ring
    linarith [h3 ▸ h2]
  -- (lglob+1)·X ≤ (cin+2)·X^(2ein+1)·X = (cin+2)·X^(2ein+2)
  have hXmul2 : Real.rpow X (2 * ein + 1 + 1) = Real.rpow X (2 * ein + 1) * X := by
    have h := Real.rpow_add hXpos (2 * ein + 1) 1
    rw [Real.rpow_one] at h
    exact h
  have h2e : (2 : ℝ) * ein + 1 + 1 = 2 * ein + 2 := by ring
  rw [h2e] at hXmul2
  calc ((lglob : ℝ) + 1) * X
      ≤ ((cin + 2) * Real.rpow X (2 * ein + 1)) * X :=
        mul_le_mul_of_nonneg_right hlglob1 (le_of_lt hXpos)
    _ = (cin + 2) * (Real.rpow X (2 * ein + 1) * X) := by ring
    _ = (cin + 2) * Real.rpow X (2 * ein + 2) := by rw [← hXmul2]

/-- Inner factor bound at `δ_in'`:
`inner.listMax.bound(δ_in') ≤ cin·(cin+2)^ein·X^((2ein+2)·ein)` with `X = 1/δ`. -/
theorem section18_innerBound_at_threshold' (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    input.inner.quality.listMax.bound (section18InnerThreshold' input δ)
      ≤ input.inner_list_polynomial.constant
          * Real.rpow (input.inner_list_polynomial.constant + 2)
              input.inner_list_polynomial.exponent
          * Real.rpow (PCP.inverseErrorScale δ)
              ((2 * input.inner_list_polynomial.exponent + 2) * input.inner_list_polynomial.exponent) := by
  set X : ℝ := PCP.inverseErrorScale δ with hXdef
  set cin := input.inner_list_polynomial.constant with hcin
  set ein := input.inner_list_polynomial.exponent with hein
  set din := section18InnerThreshold' input δ with hdin
  have hXpos : 0 < X := by rw [hXdef]; unfold PCP.inverseErrorScale; exact div_pos one_pos hδ0
  have hcin_pos : 0 < cin := input.inner_list_polynomial.constant_pos
  have hein_nn : 0 ≤ ein := input.inner_list_polynomial.exponent_nonneg
  have hdin0 : 0 < din := section18InnerThreshold'_pos input hδ0
  have hdin1 : din < 1 := section18InnerThreshold'_lt_one input hδ0 hδ1
  -- inner poly bound at δ_in': inner.bound(din) ≤ cin·(1/din)^ein
  have hbin : input.inner.quality.listMax.bound din
      ≤ cin * Real.rpow (PCP.inverseErrorScale din) ein := by
    have := input.inner_list_polynomial.bound din hdin0 hdin1
    rw [hcin, hein]; exact this
  -- 1/din ≤ (cin+2)·X^(2ein+2)
  have hinv : PCP.inverseErrorScale din ≤ (cin + 2) * Real.rpow X (2 * ein + 2) := by
    rw [hdin, hXdef, hcin, hein]; exact section18InnerThreshold'_inv_le input hδ0 hδ1
  have hinv_pos : 0 < PCP.inverseErrorScale din := by
    unfold PCP.inverseErrorScale; exact div_pos one_pos hdin0
  -- (1/din)^ein ≤ ((cin+2)·X^(2ein+2))^ein
  have hrpow_mono : Real.rpow (PCP.inverseErrorScale din) ein
      ≤ Real.rpow ((cin + 2) * Real.rpow X (2 * ein + 2)) ein :=
    Real.rpow_le_rpow (le_of_lt hinv_pos) hinv hein_nn
  -- ((cin+2)·X^(2ein+2))^ein = (cin+2)^ein·X^((2ein+2)·ein)
  have hsplit : Real.rpow ((cin + 2) * Real.rpow X (2 * ein + 2)) ein
      = Real.rpow (cin + 2) ein * Real.rpow X ((2 * ein + 2) * ein) := by
    have hmr : Real.rpow ((cin + 2) * Real.rpow X (2 * ein + 2)) ein
        = Real.rpow (cin + 2) ein * Real.rpow (Real.rpow X (2 * ein + 2)) ein :=
      Real.mul_rpow (by linarith) (le_of_lt (Real.rpow_pos_of_pos hXpos _))
    have hrr : Real.rpow (Real.rpow X (2 * ein + 2)) ein = Real.rpow X ((2 * ein + 2) * ein) :=
      (Real.rpow_mul (le_of_lt hXpos) (2 * ein + 2) ein).symm
    rw [hmr, hrr]
  calc input.inner.quality.listMax.bound din
      ≤ cin * Real.rpow (PCP.inverseErrorScale din) ein := hbin
    _ ≤ cin * (Real.rpow (cin + 2) ein * Real.rpow X ((2 * ein + 2) * ein)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hcin_pos)
          calc Real.rpow (PCP.inverseErrorScale din) ein
              ≤ Real.rpow ((cin + 2) * Real.rpow X (2 * ein + 2)) ein := hrpow_mono
            _ = Real.rpow (cin + 2) ein * Real.rpow X ((2 * ein + 2) * ein) := hsplit
    _ = cin * Real.rpow (cin + 2) ein * Real.rpow X ((2 * ein + 2) * ein) := by ring


/-- The enlarged composed list-size profile is polynomial in `1/δ`.  With the inner factor
read at the separate inner threshold `δ_in' = δ/(l'_in+1)`, the chain is:
`1/δ_in' ≤ (cin+2)·X^(2ein+2)` (`section18InnerThreshold'_inv_le`), so the inner factor
`inner.bound(δ_in')+1 ≤ (Cb+1)·X^A` with `Cb = cin·(cin+2)^ein`, `A = (2ein+2)·ein`
(`section18_innerBound_at_threshold'`); and `1/δ_out = (l_in(δ_in')+1)/δ ≤ (Cb+2)·X^(A+1)`,
so `outer.bound(δ_out) ≤ cout·(Cb+2)^eout·X^((A+1)·eout)`.  Product exponent
`A + (A+1)·eout`; still `δ^{-O(1)}`. -/
def section18ComposedListMax'_polynomialWitness (input : Section18CompositionInput) :
    PolynomialListBoundWitness (section18ComposedListMax' input).bound where
  constant :=
    (input.inner_list_polynomial.constant
        * Real.rpow (input.inner_list_polynomial.constant + 2) input.inner_list_polynomial.exponent
        + 1)
      * input.outer_list_polynomial.constant
      * Real.rpow (input.inner_list_polynomial.constant
          * Real.rpow (input.inner_list_polynomial.constant + 2) input.inner_list_polynomial.exponent
          + 2) input.outer_list_polynomial.exponent
  exponent :=
    (2 * input.inner_list_polynomial.exponent + 2) * input.inner_list_polynomial.exponent
      + ((2 * input.inner_list_polynomial.exponent + 2) * input.inner_list_polynomial.exponent + 1)
        * input.outer_list_polynomial.exponent
  constant_pos := by
    have hcin : 0 < input.inner_list_polynomial.constant := input.inner_list_polynomial.constant_pos
    have hcout : 0 < input.outer_list_polynomial.constant := input.outer_list_polynomial.constant_pos
    have hrp1 : 0 < Real.rpow (input.inner_list_polynomial.constant + 2)
        input.inner_list_polynomial.exponent := Real.rpow_pos_of_pos (by linarith) _
    have hCb : 0 < input.inner_list_polynomial.constant
        * Real.rpow (input.inner_list_polynomial.constant + 2) input.inner_list_polynomial.exponent :=
      mul_pos hcin hrp1
    have hrp2 : 0 < Real.rpow (input.inner_list_polynomial.constant
        * Real.rpow (input.inner_list_polynomial.constant + 2) input.inner_list_polynomial.exponent
        + 2) input.outer_list_polynomial.exponent := Real.rpow_pos_of_pos (by linarith) _
    positivity
  exponent_nonneg := by
    have hin : 0 ≤ input.inner_list_polynomial.exponent := input.inner_list_polynomial.exponent_nonneg
    have hout : 0 ≤ input.outer_list_polynomial.exponent := input.outer_list_polynomial.exponent_nonneg
    have hA : 0 ≤ (2 * input.inner_list_polynomial.exponent + 2) * input.inner_list_polynomial.exponent :=
      mul_nonneg (by linarith) hin
    have h1 : 0 ≤ ((2 * input.inner_list_polynomial.exponent + 2) * input.inner_list_polynomial.exponent + 1)
        * input.outer_list_polynomial.exponent := mul_nonneg (by linarith) hout
    linarith
  bound := by
    intro δ hδ0 hδ1
    set X : ℝ := PCP.inverseErrorScale δ with hXdef
    set cin := input.inner_list_polynomial.constant with hcin
    set cout := input.outer_list_polynomial.constant with hcout
    set ein := input.inner_list_polynomial.exponent with hein
    set eout := input.outer_list_polynomial.exponent with heout
    have hXpos : 0 < X := by rw [hXdef]; unfold PCP.inverseErrorScale; exact div_pos one_pos hδ0
    have hX1 : 1 ≤ X := by rw [hXdef]; unfold PCP.inverseErrorScale; rw [le_div_iff₀ hδ0]; linarith
    have hcin_pos : 0 < cin := input.inner_list_polynomial.constant_pos
    have hcout_pos : 0 < cout := input.outer_list_polynomial.constant_pos
    have hein_nn : 0 ≤ ein := input.inner_list_polynomial.exponent_nonneg
    have heout_nn : 0 ≤ eout := input.outer_list_polynomial.exponent_nonneg
    set din : ℝ := section18InnerThreshold' input δ with hdin
    set θ : ℝ := section18OuterThreshold input δ with hθdef
    have hdin0 : 0 < din := section18InnerThreshold'_pos input hδ0
    have hdin1 : din < 1 := section18InnerThreshold'_lt_one input hδ0 hδ1
    have hθ0 : 0 < θ := section18OuterThreshold_pos input hδ0
    have hθ1 : θ < 1 := section18OuterThreshold_lt_one input hδ0 hδ1
    -- A := (2ein+2)·ein,  Cb := cin·(cin+2)^ein
    set A : ℝ := (2 * ein + 2) * ein with hA
    set Cb : ℝ := cin * Real.rpow (cin + 2) ein with hCb
    have hCb0 : 0 < Cb := by rw [hCb]; exact mul_pos hcin_pos (Real.rpow_pos_of_pos (by linarith) _)
    have hA_nn : 0 ≤ A := by rw [hA]; exact mul_nonneg (by linarith) hein_nn
    have hXA_ge1 : (1 : ℝ) ≤ Real.rpow X A := Real.one_le_rpow hX1 hA_nn
    have hXApos : 0 < Real.rpow X A := Real.rpow_pos_of_pos hXpos A
    -- inner.bound(din) ≤ Cb·X^A
    have hbin : input.inner.quality.listMax.bound din ≤ Cb * Real.rpow X A := by
      have := section18_innerBound_at_threshold' input hδ0 hδ1
      rw [hCb, hA, hdin, hXdef, hcin, hein]; exact this
    have hbin_nn : 0 ≤ input.inner.quality.listMax.bound din :=
      le_of_lt (input.inner.quality.listMax.positive _ hdin0 hdin1)
    -- inner factor: inner.bound(din)+1 ≤ (Cb+1)·X^A
    have hinnerFactor : input.inner.quality.listMax.bound din + 1 ≤ (Cb + 1) * Real.rpow X A := by
      have h : Cb * Real.rpow X A + 1 ≤ Cb * Real.rpow X A + Real.rpow X A := by linarith
      have hrw : Cb * Real.rpow X A + Real.rpow X A = (Cb + 1) * Real.rpow X A := by ring
      linarith [hrw ▸ h]
    -- l_in(din) = ⌈inner.bound(din)⌉₊ ; (L+1) ≤ inner.bound(din)+2 ≤ (Cb+2)·X^A
    set L : ℕ := section18InnerListLen input din with hLdef
    have hLcast : (L : ℝ) ≤ input.inner.quality.listMax.bound din + 1 := by
      rw [hLdef]; unfold section18InnerListLen
      exact le_of_lt (Nat.ceil_lt_add_one hbin_nn)
    have hLplus1 : (L : ℝ) + 1 ≤ (Cb + 2) * Real.rpow X A := by
      have h1 : (L : ℝ) + 1 ≤ input.inner.quality.listMax.bound din + 2 := by linarith
      have h2 : input.inner.quality.listMax.bound din + 2 ≤ Cb * Real.rpow X A + 2 := by linarith
      have h3 : Cb * Real.rpow X A + 2 ≤ Cb * Real.rpow X A + 2 * Real.rpow X A := by nlinarith [hXA_ge1]
      have hrw : Cb * Real.rpow X A + 2 * Real.rpow X A = (Cb + 2) * Real.rpow X A := by ring
      linarith [hrw ▸ h3]
    -- 1/θ = (L+1)·X
    have hinvθ : PCP.inverseErrorScale θ = ((L : ℝ) + 1) * X := by
      unfold PCP.inverseErrorScale
      rw [hθdef]
      unfold section18OuterThreshold
      rw [hXdef]
      unfold PCP.inverseErrorScale
      rw [hLdef, hdin]
      field_simp
    -- 1/θ ≤ (Cb+2)·X^(A+1)
    have hXmulA1 : Real.rpow X (A + 1) = Real.rpow X A * X := by
      have h := Real.rpow_add hXpos A 1; rw [Real.rpow_one] at h; exact h
    have hinvθ_le : PCP.inverseErrorScale θ ≤ (Cb + 2) * Real.rpow X (A + 1) := by
      rw [hinvθ, hXmulA1]
      have := mul_le_mul_of_nonneg_right hLplus1 (le_of_lt hXpos)
      calc ((L : ℝ) + 1) * X ≤ ((Cb + 2) * Real.rpow X A) * X := this
        _ = (Cb + 2) * (Real.rpow X A * X) := by ring
    -- outer.bound(θ) ≤ cout·(1/θ)^eout
    have hbout : input.outer.quality.listMax.bound θ
        ≤ cout * Real.rpow (PCP.inverseErrorScale θ) eout := by
      have := input.outer_list_polynomial.bound θ hθ0 hθ1; rw [hcout, heout]; exact this
    have hinvθ_pos : 0 < PCP.inverseErrorScale θ := by
      unfold PCP.inverseErrorScale; exact div_pos one_pos hθ0
    have hrpow_mono : Real.rpow (PCP.inverseErrorScale θ) eout
        ≤ Real.rpow ((Cb + 2) * Real.rpow X (A + 1)) eout :=
      Real.rpow_le_rpow (le_of_lt hinvθ_pos) hinvθ_le heout_nn
    have hsplit : Real.rpow ((Cb + 2) * Real.rpow X (A + 1)) eout
        = Real.rpow (Cb + 2) eout * Real.rpow X ((A + 1) * eout) := by
      have hmr : Real.rpow ((Cb + 2) * Real.rpow X (A + 1)) eout
          = Real.rpow (Cb + 2) eout * Real.rpow (Real.rpow X (A + 1)) eout :=
        Real.mul_rpow (by linarith) (le_of_lt (Real.rpow_pos_of_pos hXpos _))
      have hrr : Real.rpow (Real.rpow X (A + 1)) eout = Real.rpow X ((A + 1) * eout) :=
        (Real.rpow_mul (le_of_lt hXpos) (A + 1) eout).symm
      rw [hmr, hrr]
    have houterFactor : input.outer.quality.listMax.bound θ
        ≤ cout * Real.rpow (Cb + 2) eout * Real.rpow X ((A + 1) * eout) := by
      calc input.outer.quality.listMax.bound θ
          ≤ cout * Real.rpow (PCP.inverseErrorScale θ) eout := hbout
        _ ≤ cout * (Real.rpow (Cb + 2) eout * Real.rpow X ((A + 1) * eout)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hcout_pos)
              calc Real.rpow (PCP.inverseErrorScale θ) eout
                  ≤ Real.rpow ((Cb + 2) * Real.rpow X (A + 1)) eout := hrpow_mono
                _ = Real.rpow (Cb + 2) eout * Real.rpow X ((A + 1) * eout) := hsplit
        _ = cout * Real.rpow (Cb + 2) eout * Real.rpow X ((A + 1) * eout) := by ring
    show (input.inner.quality.listMax.bound din + 1) * input.outer.quality.listMax.bound θ
        ≤ ((Cb + 1) * cout * Real.rpow (Cb + 2) eout) * Real.rpow X (A + (A + 1) * eout)
    have hinnerF_nn : 0 ≤ input.inner.quality.listMax.bound din + 1 := by linarith
    have houterF_nn : 0 ≤ input.outer.quality.listMax.bound θ :=
      le_of_lt (input.outer.quality.listMax.positive θ hθ0 hθ1)
    have hmul : (input.inner.quality.listMax.bound din + 1) * input.outer.quality.listMax.bound θ
        ≤ ((Cb + 1) * Real.rpow X A)
            * (cout * Real.rpow (Cb + 2) eout * Real.rpow X ((A + 1) * eout)) :=
      mul_le_mul hinnerFactor houterFactor houterF_nn (by positivity)
    have hXcombine : Real.rpow X A * Real.rpow X ((A + 1) * eout) = Real.rpow X (A + (A + 1) * eout) :=
      (Real.rpow_add hXpos A ((A + 1) * eout)).symm
    refine le_trans hmul ?_
    have : ((Cb + 1) * Real.rpow X A)
            * (cout * Real.rpow (Cb + 2) eout * Real.rpow X ((A + 1) * eout))
        = ((Cb + 1) * cout * Real.rpow (Cb + 2) eout) * (Real.rpow X A * Real.rpow X ((A + 1) * eout)) := by ring
    rw [this, hXcombine]


/-- The composed list-size profile (the paper's composed list size
`l_in · l_out`): the product bound `(l_in(δ) + 1) · l_out(δ)`, where
`l_in = inner.quality.listMax.bound` and `l_out = outer.quality.listMax.bound`.
The `+1` absorbs the ceiling `⌈l_in⌉₊ ≤ l_in + 1` used by the message-list length
accounting.  The `δ^{-O(1)}` polynomial witness is
`section18ComposedListMax_polynomialWitness`. -/
def section18ComposedListMax (input : Section18CompositionInput) : ListBoundProfile where
  bound := fun δ =>
    (input.inner.quality.listMax.bound δ + 1) * input.outer.quality.listMax.bound δ
  positive := by
    intro δ hδ0 hδ1
    have hin : 0 < input.inner.quality.listMax.bound δ :=
      input.inner.quality.listMax.positive δ hδ0 hδ1
    have hout : 0 < input.outer.quality.listMax.bound δ :=
      input.outer.quality.listMax.positive δ hδ0 hδ1
    have h1 : 0 < input.inner.quality.listMax.bound δ + 1 := by linarith
    exact mul_pos h1 hout
  decreasing := by
    intro δ₁ δ₂ hδ₁ hle hδ₂
    have hδ₂pos : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
    have hin : input.inner.quality.listMax.bound δ₂ ≤ input.inner.quality.listMax.bound δ₁ :=
      input.inner.quality.listMax.decreasing hδ₁ hle hδ₂
    have hout : input.outer.quality.listMax.bound δ₂ ≤ input.outer.quality.listMax.bound δ₁ :=
      input.outer.quality.listMax.decreasing hδ₁ hle hδ₂
    have hin2pos : 0 < input.inner.quality.listMax.bound δ₂ :=
      input.inner.quality.listMax.positive δ₂ hδ₂pos hδ₂
    have hout2pos : 0 < input.outer.quality.listMax.bound δ₂ :=
      input.outer.quality.listMax.positive δ₂ hδ₂pos hδ₂
    have hL : input.inner.quality.listMax.bound δ₂ + 1
        ≤ input.inner.quality.listMax.bound δ₁ + 1 := by linarith
    exact mul_le_mul hL hout (le_of_lt hout2pos) (by linarith)

/-- The composed list-size profile `(l_in + 1) · l_out` is polynomial in `1/δ`:
the product of the inner/outer polynomial list-bound witnesses (exponents add,
constants combine using `inverseErrorScale δ = 1/δ ≥ 1`).  This is the witness required by
the `listMax_polynomial` field of the Lemma 18.1 output. -/
def section18ComposedListMax_polynomialWitness (input : Section18CompositionInput) :
    PolynomialListBoundWitness (section18ComposedListMax input).bound where
  constant :=
    input.inner_list_polynomial.constant * input.outer_list_polynomial.constant
      + input.outer_list_polynomial.constant
  exponent :=
    input.inner_list_polynomial.exponent + input.outer_list_polynomial.exponent
  constant_pos := by
    have hin : 0 < input.inner_list_polynomial.constant := input.inner_list_polynomial.constant_pos
    have hout : 0 < input.outer_list_polynomial.constant := input.outer_list_polynomial.constant_pos
    have : 0 < input.inner_list_polynomial.constant * input.outer_list_polynomial.constant :=
      mul_pos hin hout
    linarith
  exponent_nonneg := by
    have hin : 0 ≤ input.inner_list_polynomial.exponent := input.inner_list_polynomial.exponent_nonneg
    have hout : 0 ≤ input.outer_list_polynomial.exponent := input.outer_list_polynomial.exponent_nonneg
    linarith
  bound := by
    intro δ hδ0 hδ1
    set X : ℝ := PCP.inverseErrorScale δ with hXdef
    set cin := input.inner_list_polynomial.constant with hcin
    set cout := input.outer_list_polynomial.constant with hcout
    set ein := input.inner_list_polynomial.exponent with hein
    set eout := input.outer_list_polynomial.exponent with heout
    have hXpos : 0 < X := by
      rw [hXdef]; unfold PCP.inverseErrorScale
      exact div_pos one_pos hδ0
    have hX1 : 1 ≤ X := by
      rw [hXdef]; unfold PCP.inverseErrorScale
      rw [le_div_iff₀ hδ0]; linarith
    have hcin_pos : 0 < cin := input.inner_list_polynomial.constant_pos
    have hcout_pos : 0 < cout := input.outer_list_polynomial.constant_pos
    have hbout : input.outer.quality.listMax.bound δ ≤ cout * Real.rpow X eout := by
      have := input.outer_list_polynomial.bound δ hδ0 hδ1
      rw [hcout, heout, hXdef]; exact this
    have hrpow_ein_pos : 0 < Real.rpow X ein := Real.rpow_pos_of_pos hXpos ein
    have hrpow_eout_pos : 0 < Real.rpow X eout := Real.rpow_pos_of_pos hXpos eout
    have hout_nn : 0 ≤ input.outer.quality.listMax.bound δ :=
      le_of_lt (input.outer.quality.listMax.positive δ hδ0 hδ1)
    have hexp_le : Real.rpow X eout ≤ Real.rpow X (ein + eout) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [input.inner_list_polynomial.exponent_nonneg])
    have hadd : Real.rpow X (ein + eout) = Real.rpow X ein * Real.rpow X eout :=
      Real.rpow_add hXpos ein eout
    show (input.inner.quality.listMax.bound δ + 1) * input.outer.quality.listMax.bound δ
        ≤ (cin * cout + cout) * Real.rpow X (ein + eout)
    have hstep1 :
        (input.inner.quality.listMax.bound δ + 1) * input.outer.quality.listMax.bound δ
          ≤ (cin * Real.rpow X ein + 1) * (cout * Real.rpow X eout) := by
      have hbin : input.inner.quality.listMax.bound δ ≤ cin * Real.rpow X ein := by
        have := input.inner_list_polynomial.bound δ hδ0 hδ1
        rw [hcin, hein, hXdef]; exact this
      apply mul_le_mul
      · linarith
      · exact hbout
      · exact hout_nn
      · have : 0 ≤ cin * Real.rpow X ein := mul_nonneg (le_of_lt hcin_pos) (le_of_lt hrpow_ein_pos)
        linarith
    have hstep2 :
        (cin * Real.rpow X ein + 1) * (cout * Real.rpow X eout)
          ≤ (cin * cout + cout) * Real.rpow X (ein + eout) := by
      rw [hadd]
      have hcc_nn : 0 ≤ cin * cout := mul_nonneg (le_of_lt hcin_pos) (le_of_lt hcout_pos)
      nlinarith [mul_nonneg hcc_nn (le_of_lt hrpow_ein_pos), hrpow_eout_pos,
        mul_nonneg (mul_nonneg hcc_nn (le_of_lt hrpow_ein_pos)) (le_of_lt hrpow_eout_pos)]
    exact le_trans hstep1 hstep2

/-- The composed quality: `δ_min` set verbatim to
`lemma181CompositionDeltaMin` at the explicit exponent (so the output's
`deltaMin_eq` is `rfl`), and the polynomial list-size profile above. -/
def section18ComposedQuality (input : Section18CompositionInput) : LDRCQuality where
  deltaMin :=
    lemma181CompositionDeltaMin input.toLemma181Input
      (lemma181ExplicitExponent input.toLemma181Input)
  listMax := section18ComposedListMaxWithTargets input
  deltaMin_pos := lemma181CompositionDeltaMin_explicit_pos input.toLemma181Input
  deltaMin_lt_one := lemma181CompositionDeltaMin_explicit_lt_one input.toLemma181Input

/-- **Exponent-form composed quality.**  Identical to
`section18ComposedQuality` except the `listMax` profile evaluates the outer factor at the
exponent-form threshold `δ^{A_T+1}` (`section18ComposedListMaxWithTargetsExp`), so the list
scale `Ktarget` enters the soundness constant rather than the field-size floor.  The
`deltaMin` is unchanged (`lemma181CompositionDeltaMin`). -/
def section18ComposedQualityExp (input : Section18CompositionInput) : LDRCQuality where
  deltaMin :=
    lemma181CompositionDeltaMin input.toLemma181Input
      (lemma181ExplicitExponent input.toLemma181Input)
  listMax := section18ComposedListMaxWithTargetsExp input
  deltaMin_pos := lemma181CompositionDeltaMin_explicit_pos input.toLemma181Input
  deltaMin_lt_one := lemma181CompositionDeltaMin_explicit_lt_one input.toLemma181Input

/--
Card of a `Σ`-type subtype cut out by a base predicate `p` on the first factor and
a fiber predicate `q` on the second, as the sum over qualifying first factors of the
inner-fiber cards.  The combinatorial backbone of the composed graph's product
regularity (left/right degree and tuple multiplicity all instantiate this). -/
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

/-- **Constant-fiber average split (real-valued Fubini).**  If `sample : Ω → Point`
has constant nonempty fibers of size `N`, the uniform average of `Z` equals the
average over `Point` of the per-fiber averages.  Used for the §18.4(b) leaf/position
marginal. -/
theorem section18_avg_eq_avg_fiber {Ω Point : Type*} [Fintype Ω] [Fintype Point]
    [DecidableEq Point] (sample : Ω → Point)
    (N : ℕ) (hfiber : ∀ point : Point, Fintype.card {ω : Ω // sample ω = point} = N)
    (Z : Ω → ℝ) :
    Probability.avg Z =
      Probability.avg (fun point : Point =>
        Probability.avg (fun ω : {ω : Ω // sample ω = point} => Z ω.1)) := by
  classical
  let β : Point → Type _ := fun point => {ω : Ω // sample ω = point}
  let e : Ω ≃ Sigma β :=
    { toFun := fun ω => ⟨sample ω, ⟨ω, rfl⟩⟩
      invFun := fun pf => pf.2.1
      left_inv := fun ω => rfl
      right_inv := by rintro ⟨point, ω, hω⟩; cases hω; rfl }
  have hreindex : Probability.avg Z = Probability.avg (fun pf : Sigma β => Z pf.2.1) := by
    unfold Probability.avg
    rw [Fintype.card_congr e]
    congr 1
    exact (Fintype.sum_equiv e (fun ω => Z ω) (fun pf : Sigma β => Z pf.2.1)
      (fun _ => rfl))
  rw [hreindex]
  -- Split the Σ-average.
  have hcard_sigma : Fintype.card (Sigma β) = Fintype.card Point * N := by
    rw [Fintype.card_sigma]
    calc (∑ point : Point, Fintype.card (β point)) = ∑ _point : Point, N :=
          Finset.sum_congr rfl (fun point _ => hfiber point)
      _ = Fintype.card Point * N := by simp
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- Degenerate `N = 0`: every fiber empty, so both sides are `0`.
    have hΩempty : IsEmpty Ω := by
      rw [← not_nonempty_iff]
      rintro ⟨ω⟩
      have : Fintype.card {ω' : Ω // sample ω' = sample ω} = 0 := by rw [hfiber]; exact hN
      rw [Fintype.card_eq_zero_iff] at this
      exact this.elim ⟨ω, rfl⟩
    have hlhs : Probability.avg (fun pf : Sigma β => Z pf.2.1) = 0 := by
      unfold Probability.avg
      rw [hcard_sigma, hN]; simp
    rw [hlhs]
    unfold Probability.avg
    rw [eq_comm, div_eq_zero_iff]
    left
    apply Finset.sum_eq_zero
    intro point _
    have hc : Fintype.card (β point) = 0 := by rw [hfiber point]; exact hN
    rw [Fintype.card_eq_zero_iff] at hc
    have : IsEmpty (β point) := hc
    rw [Finset.sum_eq_zero (fun b _ => isEmptyElim b)]
    simp
  · have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
    unfold Probability.avg
    rw [Fintype.sum_sigma, hcard_sigma, Nat.cast_mul]
    have hinner : (∑ point : Point, (∑ b : β point, Z (⟨point, b⟩ : Sigma β).2.1) /
          (Fintype.card (β point) : ℝ)) =
        (∑ point : Point, ∑ b : β point, Z b.1) / (N : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro point _
      rw [hfiber point]
    rw [hinner]
    rw [div_div]
    congr 1
    rw [mul_comm]

/-- **`eventProb` constant-fiber split.**  The `eventProb`-level form of
`section18_avg_eq_avg_fiber`: with constant fibers, the event probability equals the
leaf-average of the per-fiber conditional probabilities. -/
theorem section18_eventProb_eq_avg_fiber {Ω Point : Type*} [Fintype Ω] [Fintype Point]
    [DecidableEq Point] (sample : Ω → Point)
    (N : ℕ) (hfiber : ∀ point : Point, Fintype.card {ω : Ω // sample ω = point} = N)
    (E : Ω → Prop) :
    Probability.eventProb E =
      Probability.avg (fun point : Point =>
        @Probability.eventProb {ω : Ω // sample ω = point} (Subtype.fintype _)
          (fun ω => E ω.1)) := by
  classical
  have hsplit := section18_avg_eq_avg_fiber sample N hfiber
    (fun ω => if E ω then (1 : ℝ) else 0)
  unfold Probability.eventProb
  rw [hsplit]

/-- **Per-fiber `eventProb` bound averages (constant fibers).**  If `sample` has
constant nonempty fibers of size `N` and on every fiber the conditional `eventProb`
of `E` is `≤ g point`, then `eventProb E ≤ Probability.avg g`.  The §18.4(b) leaf-conditioning
step (per-leaf position-marginal bounds average to the readout). -/
theorem section18_eventProb_le_avg_fiber {Ω Point : Type*} [Fintype Ω] [Fintype Point]
    [DecidableEq Point] (sample : Ω → Point)
    (N : ℕ) (hfiber : ∀ point : Point, Fintype.card {ω : Ω // sample ω = point} = N)
    (E : Ω → Prop) (g : Point → ℝ)
    (hbound : ∀ point : Point,
      @Probability.eventProb {ω : Ω // sample ω = point} (Subtype.fintype _)
        (fun ω => E ω.1) ≤ g point) :
    Probability.eventProb E ≤ Probability.avg g := by
  classical
  rw [section18_eventProb_eq_avg_fiber sample N hfiber E]
  unfold Probability.avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun point _ => hbound point)

/-- `eventProb` as a subtype-cardinality ratio (self-contained, from `Probability.avg`). -/
private theorem section18_eventProb_eq_cardSubtype_div {Ω : Type*} [Fintype Ω]
    (E : Ω → Prop) [DecidablePred E] :
    Probability.eventProb E = (Fintype.card {ω : Ω // E ω} : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  unfold Probability.eventProb Probability.avg
  rw [Fintype.card_subtype]
  congr 1
  rw [← Finset.sum_boole (p := E) (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : E ω <;> simp [h]

/-- From `eventProb E ≤ C`, recover the subtype-card bound `card {ω // E ω} ≤ C·card Ω`
(holds even when `Ω` is empty). -/
private theorem section18_cardSubtype_le_of_eventProb_le {Ω : Type*} [Fintype Ω]
    (E : Ω → Prop) [DecidablePred E] {C : ℝ}
    (h : Probability.eventProb E ≤ C) :
    (Fintype.card {ω : Ω // E ω} : ℝ) ≤ C * (Fintype.card Ω : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with hcard | hcard
  · have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp hcard
    have hsub : Fintype.card {ω : Ω // E ω} = 0 := by
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ω => this.elim ω.1⟩
    rw [hsub, hcard]; simp
  · have hcardR : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hcard
    rw [section18_eventProb_eq_cardSubtype_div, div_le_iff₀ hcardR] at h
    exact h

/-- **Generic dependent-`Σ` fiber reduction.**  A uniform per-base bound `C` on each
fiber's `eventProb` lifts to the same bound on the total `Σ`-`eventProb`.  This is the
index-agnostic backbone of `section18_soundness_fiberReduction`, reused for the
leaf-filtered base of the §18.4(b) within-leaf position marginal. -/
theorem section18_eventProb_sigma_le_of_fiber {J : Type*} [Fintype J] [DecidableEq J]
    {β : J → Type*} [∀ j, Fintype (β j)]
    (Bad : (Σ j, β j) → Prop) [DecidablePred Bad] {C : ℝ} (hC : 0 ≤ C)
    (hfiber : ∀ j : J, Probability.eventProb (fun b : β j => Bad ⟨j, b⟩) ≤ C) :
    Probability.eventProb Bad ≤ C := by
  classical
  refine Probability.eventProb_le_of_fiber_card_bound
    (f := fun s : (Σ j, β j) => s.1) (E := Bad) hC (fun j => ?_)
  -- `{s // s.1 = j ∧ Bad s} ≃ {b : β j // Bad ⟨j,b⟩}`
  have hbad : Fintype.card {s : (Σ j', β j') // s.1 = j ∧ Bad s}
      = Fintype.card {b : β j // Bad ⟨j, b⟩} :=
    Fintype.card_congr
      { toFun := fun s => ⟨s.2.1 ▸ s.1.2, by
          obtain ⟨⟨j', b⟩, hj, hbad⟩ := s; cases hj; exact hbad⟩
        invFun := fun y => ⟨⟨j, y.1⟩, rfl, y.2⟩
        left_inv := by rintro ⟨⟨j', b⟩, (rfl : j' = j), hbad⟩; rfl
        right_inv := by rintro ⟨b, hbad⟩; rfl }
  have hfib : Fintype.card {s : (Σ j', β j') // s.1 = j} = Fintype.card (β j) :=
    Fintype.card_congr
      { toFun := fun s => s.2 ▸ s.1.2
        invFun := fun b => ⟨⟨j, b⟩, rfl⟩
        left_inv := by rintro ⟨⟨j', b⟩, (rfl : j' = j)⟩; rfl
        right_inv := by intro b; rfl }
  rw [hbad, hfib]
  exact section18_cardSubtype_le_of_eventProb_le (fun b : β j => Bad ⟨j, b⟩) (hfiber j)

/-- The inner instance `G_in^I`'s edge count is `|A_in| · degleft_in`: the
left-regular fiber sum over the inner left vertices (`output_leftDegree_eq`). -/
theorem section18_innerEdgeCard (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    @Fintype.card (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      = Fintype.card input.inner.uniformStructure.A * input.inner.params.degLeft := by
  classical
  let := (section18InnerInstance input geom tupleD e_out).fintypeEdge
  have hfib : @Fintype.card (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      = Fintype.card (Σ a_in : input.inner.uniformStructure.A,
          {e : (section18InnerInstance input geom tupleD e_out).Edge //
            (section18InnerInstance input geom tupleD e_out).left e = a_in}) :=
    (Fintype.card_congr
      (Equiv.sigmaFiberEquiv (section18InnerInstance input geom tupleD e_out).left)).symm
  rw [hfib, Fintype.card_sigma]
  have hinner : ∀ a_in : input.inner.uniformStructure.A,
      Fintype.card {e : (section18InnerInstance input geom tupleD e_out).Edge //
        (section18InnerInstance input geom tupleD e_out).left e = a_in}
        = input.inner.params.degLeft := fun a_in => input.inner.output_leftDegree_eq _ a_in
  rw [Finset.sum_congr rfl (fun a_in _ => hinner a_in), Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

/-- The number of outer edges whose right endpoint carries tuple-index `i` is
`tupleMult_out · degright_out`: the right-regular fiber sum over the outer right
vertices of tuple-index `i` (`output_rightDegree_eq` and `tupleIndex_regular`). -/
theorem section18_outerEdgeByTupleCard (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (i : Fin input.outer.tupleCount) :
    (Finset.univ.filter (fun e_out =>
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleIndex
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e_out)
          = i)).card
      = (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleMultiplicity *
          input.outer.params.degRight := by
  classical
  set Gout := (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph with hGout
  set s : Finset Gout.graph.Edge :=
    Finset.univ.filter (fun e_out => Gout.tupleIndex (Gout.graph.right e_out) = i) with hs
  set t : Finset Gout.graph.B :=
    Finset.univ.filter (fun b => Gout.tupleIndex b = i) with ht
  have Hmaps : (s : Set Gout.graph.Edge).MapsTo (fun e_out => Gout.graph.right e_out) t := by
    intro e_out he
    simp only [hs, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at he
    simp only [ht, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
    exact he
  rw [Finset.card_eq_sum_card_fiberwise Hmaps]
  have hfiber : ∀ b ∈ t,
      (s.filter (fun e_out => Gout.graph.right e_out = b)).card
        = input.outer.params.degRight := by
    intro b hb
    simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have heq : s.filter (fun e_out => Gout.graph.right e_out = b)
        = Finset.univ.filter (fun e_out => Gout.graph.right e_out = b) := by
      ext e_out
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h2⟩; exact h2
      · intro h2
        refine ⟨?_, h2⟩
        rw [h2]; exact hb
    rw [heq]
    have h := input.outer.output_rightDegree_eq (geom.outerTuple input tupleD) b
    rwa [ComposableConstraintGraph.rightDegreeAt, Fintype.card_subtype] at h
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have htcard : t.card = Gout.tupleMultiplicity := by
    have h := Gout.tupleIndex_regular i
    rwa [Fintype.card_subtype] at h
  rw [htcard]

/-- **Product tuple-multiplicity regularity** (paper step 7): the
number of composed edges with tuple-index `i` is the constant
`tupleMult_out · degright_out · |A_in| · degleft_in`.  Proved via
`card_sigmaSubtype_and` (the condition constrains only the outer factor), the inner
edge count `section18_innerEdgeCard`, and the outer-edge-by-tuple count
`section18_outerEdgeByTupleCard`. -/
theorem section18_composedTupleIndexRegular (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (i : Fin input.outer.tupleCount) :
    letI : Fintype (section18ComposedEdge input geom tupleD) :=
      (section18ComposedGraph input geom tupleD).fintypeEdge
    Fintype.card {e : section18ComposedEdge input geom tupleD //
        section18ComposedTupleIndex input geom tupleD e = i}
      = (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleMultiplicity *
          input.outer.params.degRight *
          Fintype.card input.inner.uniformStructure.A *
          input.inner.params.degLeft := by
  classical
  let : Fintype (section18ComposedEdge input geom tupleD) :=
    (section18ComposedGraph input geom tupleD).fintypeEdge
  let : ∀ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
      Fintype (section18InnerInstance input geom tupleD e_out).Edge :=
    fun e_out => (section18InnerInstance input geom tupleD e_out).fintypeEdge
  have hrw : Fintype.card {e : section18ComposedEdge input geom tupleD //
        section18ComposedTupleIndex input geom tupleD e = i}
      = Fintype.card {e : section18ComposedEdge input geom tupleD //
          ((fun e_out => (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleIndex
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e_out)
                = i) e.1)
            ∧ (fun _ _ => True) e.1 e.2} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun e => by
      constructor
      · intro h; exact ⟨h, trivial⟩
      · rintro ⟨h, _⟩; exact h))
  have hcard := card_sigmaSubtype_and
    (α := (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (β := fun e_out => (section18InnerInstance input geom tupleD e_out).Edge)
    (p := fun e_out => (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleIndex
      ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e_out) = i)
    (q := fun _ _ => (True : Prop))
  rw [hrw]
  dsimp only
  refine hcard.trans ?_
  have hfiber : ∀ e_out ∈ Finset.univ.filter (fun e_out =>
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleIndex
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e_out) = i),
      Fintype.card {_b : (section18InnerInstance input geom tupleD e_out).Edge // True}
        = Fintype.card input.inner.uniformStructure.A * input.inner.params.degLeft := by
    intro e_out _
    rw [← section18_innerEdgeCard input geom tupleD e_out]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
    section18_outerEdgeByTupleCard input geom tupleD i]
  ring

/-- The composed graph's total edge count is `|E_out| · (|A_in| · degleft_in)`: the
constant-fiber `Σ`-sum over outer edges (`section18_innerEdgeCard`). -/
theorem section18_composedEdgeCard (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point) :
    Fintype.card (section18ComposedGraph input geom tupleD).Edge
      = Fintype.card (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge
          * (Fintype.card input.inner.uniformStructure.A * input.inner.params.degLeft) := by
  classical
  let : ∀ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
      Fintype (section18InnerInstance input geom tupleD e_out).Edge :=
    fun e_out => (section18InnerInstance input geom tupleD e_out).fintypeEdge
  have hsig : Fintype.card (section18ComposedGraph input geom tupleD).Edge
      = ∑ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
          @Fintype.card (section18InnerInstance input geom tupleD e_out).Edge
            (section18InnerInstance input geom tupleD e_out).fintypeEdge := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.refl _)
  rw [hsig, Finset.sum_congr rfl (fun e_out _ => section18_innerEdgeCard input geom tupleD e_out),
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The edge count of any inner instance is `|A_in| · degleft_in` (the inner is
left-regular for every input tuple).  General form used for the inner size bound. -/
theorem section18_innerInstanceEdgeCard (input : Section18CompositionInput)
    (t : Fin input.inner.tupleCount → Fin input.inner.tupleArity → input.inner.sourceDomain.Point) :
    @Fintype.card (input.inner.instanceOf t).Edge (input.inner.instanceOf t).fintypeEdge
      = Fintype.card input.inner.uniformStructure.A * input.inner.params.degLeft := by
  classical
  let := (input.inner.instanceOf t).fintypeEdge
  have hfib : @Fintype.card (input.inner.instanceOf t).Edge (input.inner.instanceOf t).fintypeEdge
      = Fintype.card (Σ a_in : input.inner.uniformStructure.A,
          {e : (input.inner.instanceOf t).Edge // (input.inner.instanceOf t).left e = a_in}) :=
    (Fintype.card_congr (Equiv.sigmaFiberEquiv (input.inner.instanceOf t).left)).symm
  rw [hfib, Fintype.card_sigma]
  have hinner : ∀ a_in : input.inner.uniformStructure.A,
      Fintype.card {e : (input.inner.instanceOf t).Edge // (input.inner.instanceOf t).left e = a_in}
        = input.inner.params.degLeft := fun a_in => input.inner.output_leftDegree_eq _ a_in
  rw [Finset.sum_congr rfl (fun a_in _ => hinner a_in), Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

/-- The diagonal sum is dominated by the product of the marginal sums (`ℕ`): the
product expands to the diagonal plus the six nonnegative off-diagonal cross-terms. -/
theorem section18_diag_le_prod (a b c x y z : ℕ) :
    a * x + b * y + c * z ≤ (a + b + c) * (x + y + z) := by
  calc a * x + b * y + c * z
      ≤ a * x + b * y + c * z + (a * y + a * z + b * x + b * z + c * x + c * y) :=
        Nat.le_add_right _ _
    _ = (a + b + c) * (x + y + z) := by ring

/-- The `Sigma.fst`-fiber over `e_out` of the composed edge type is the inner edge
type `E_in^{e_out}` (soundness fiber reduction, part a). -/
def section18_fiberFstEquiv (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    {e : section18ComposedEdge input geom tupleD // e.1 = e_out} ≃
      (section18InnerInstance input geom tupleD e_out).Edge where
  toFun := fun x => x.2 ▸ x.1.2
  invFun := fun ein => ⟨⟨e_out, ein⟩, rfl⟩
  left_inv := by rintro ⟨⟨o, ein⟩, (rfl : o = e_out)⟩; rfl
  right_inv := by intro ein; rfl

/-- The `Sigma.fst`-fiber over `e_out` intersected with a bad event `Bad` is the
inner edge subtype `{ein // Bad ⟨e_out, ein⟩}` (soundness fiber reduction, part b). -/
def section18_fiberFstBadEquiv (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (Bad : section18ComposedEdge input geom tupleD → Prop)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    {e : section18ComposedEdge input geom tupleD // e.1 = e_out ∧ Bad e} ≃
      {ein : (section18InnerInstance input geom tupleD e_out).Edge // Bad ⟨e_out, ein⟩} where
  toFun := fun x => ⟨x.2.1 ▸ x.1.2, by
    obtain ⟨⟨o, ein⟩, ho, hbad⟩ := x
    cases ho; exact hbad⟩
  invFun := fun y => ⟨⟨e_out, y.1⟩, rfl, y.2⟩
  left_inv := by rintro ⟨⟨o, ein⟩, (rfl : o = e_out), hbad⟩; rfl
  right_inv := by rintro ⟨ein, hbad⟩; rfl

/-- **Soundness fiber reduction.**  A uniform per-outer-edge bound `C` on the inner
`eventProb` of a bad event lifts to the same bound `C` on the composed `eventProb`
over the dependent `Σ`-edge — via `eventProb_le_of_fiber_card_bound` with `Sigma.fst`,
transporting the per-fiber cards through `section18_fiberFstEquiv`/`…BadEquiv`.  This
is the soundness analog of the projection step: it reduces the whole composed bad
event to per-`a_out` inner bounds (the paper's fiber identification). -/
theorem section18_soundness_fiberReduction (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (Bad : section18ComposedEdge input geom tupleD → Prop) [DecidablePred Bad] {C : ℝ} (hC : 0 ≤ C)
    (hfiber : ∀ e_out, @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
        (fun e_in => Bad (Sigma.mk e_out e_in)) ≤ C) :
    letI : ∀ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
        Fintype (section18InnerInstance input geom tupleD e_out).Edge :=
      fun e_out => (section18InnerInstance input geom tupleD e_out).fintypeEdge
    @Probability.eventProb (section18ComposedEdge input geom tupleD) inferInstance Bad ≤ C := by
  classical
  let : ∀ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
      Fintype (section18InnerInstance input geom tupleD e_out).Edge :=
    fun e_out => (section18InnerInstance input geom tupleD e_out).fintypeEdge
  refine Probability.eventProb_le_of_fiber_card_bound
    (f := fun e : section18ComposedEdge input geom tupleD => e.1) (E := Bad) hC (fun e_out => ?_)
  have hbad : Fintype.card
      {e : section18ComposedEdge input geom tupleD // e.1 = e_out ∧ Bad e}
      = Fintype.card {ein : (section18InnerInstance input geom tupleD e_out).Edge //
          Bad ⟨e_out, ein⟩} :=
    Fintype.card_congr (section18_fiberFstBadEquiv input geom tupleD Bad e_out)
  have hfib : Fintype.card {e : section18ComposedEdge input geom tupleD // e.1 = e_out}
      = @Fintype.card (section18InnerInstance input geom tupleD e_out).Edge
          (section18InnerInstance input geom tupleD e_out).fintypeEdge :=
    Fintype.card_congr (section18_fiberFstEquiv input geom tupleD e_out)
  rw [hbad, hfib]
  exact section18_cardSubtype_le_of_eventProb_le
    (fun e_in => Bad (Sigma.mk e_out e_in)) (hfiber e_out)

/-- **Inner left-marginal pushforward** (the `a_in`-uniformity for the soundness
accepts/reads identification): since the inner instance is left-regular
(every `a_in` has exactly `degleft_in` incoming edges), an event depending only on
the inner left vertex has inner `eventProb` at most its `A_in`-marginal `eventProb`.
Instance of `eventProb_comp_le_of_fiber_card_const` with `output_leftDegree_eq`. -/
theorem section18_innerLeftMarginal (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (P : input.inner.uniformStructure.A → Prop) [DecidablePred P] :
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
        (fun e_in => P ((section18InnerInstance input geom tupleD e_out).left e_in))
      ≤ Probability.eventProb P := by
  classical
  let := (section18InnerInstance input geom tupleD e_out).fintypeEdge
  refine Probability.eventProb_comp_le_of_fiber_card_const
    (fun e_in => (section18InnerInstance input geom tupleD e_out).left e_in) P
    (d := input.inner.params.degLeft) (fun a_in => ?_)
  have h := input.inner.output_leftDegree_eq
    (section18QueriedPoints input geom tupleD
      ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
      (geom.readerOmega (geom.outerTuple input tupleD)
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out)))
    a_in
  simp only [UniformLeftReaderLDRC.leftDegreeAt] at h
  exact h

/-- **Outer-edge marginal of the composed Σ-edge** (the `V`-side of the §18 soundness
cover): an event `P` depending only on the outer edge `e.1` has composed `eventProb`
at most its outer-edge `eventProb`.  Via `eventProb_comp_le_of_fiber_card_const` on
`Sigma.fst`, whose fibers `{e // e.1 = e_out}` all have the uniform size
`|A_in|·degLeft` (`section18_fiberFstEquiv` + `section18_innerEdgeCard`).  This pushes
the outer-closure event down to the `e_out`-average so `section18_outerSoundnessStep`
applies. -/
theorem section18_outerEventMarginal (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (P : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge → Prop)
    [DecidablePred P] :
    @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
        (section18ComposedGraph input geom tupleD).fintypeEdge
        (fun e => P e.1)
      ≤ Probability.eventProb P := by
  classical
  let : ∀ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
      Fintype (section18InnerInstance input geom tupleD e_out).Edge :=
    fun e_out => (section18InnerInstance input geom tupleD e_out).fintypeEdge
  refine Probability.eventProb_comp_le_of_fiber_card_const
    (f := fun e : section18ComposedEdge input geom tupleD => e.1) P
    (d := Fintype.card input.inner.uniformStructure.A * input.inner.params.degLeft)
    (fun e_out => ?_)
  rw [Fintype.card_congr (section18_fiberFstEquiv input geom tupleD e_out)]
  exact section18_innerEdgeCard input geom tupleD e_out

/-- **Random queried-point marginal**: a uniform inner edge of the
fiber `G_in^I(e_out)` induces a uniform random queried point.  For any predicate `Q` on
inner source points, the inner `eventProb` of `Q` at the random queried point of the
edge's left vertex is at most the uniform `eventProb` of `Q` over the source domain.
Proved by composing three regular-fiber marginals: `section18_innerLeftMarginal`
(edge → left vertex `a_in`, inner left-regularity), `tupleIndex_regular`
(`a_in` → tuple index, `tupleMultiplicity` fibers), and `randomPoint_regular`
(index → point, `randomPointMultiplicity` fibers). -/
theorem section18_randomPointMarginal (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (Q : input.inner.sourceDomain.Point → Prop) [DecidablePred Q] :
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      (fun e_in => Q (geom.randomPoint (input.inner.uniformStructure.tupleIndex
        ((section18InnerInstance input geom tupleD e_out).left e_in))))
      ≤ Probability.eventProb Q := by
  classical
  refine le_trans (section18_innerLeftMarginal input geom tupleD e_out
    (fun a_in => Q (geom.randomPoint (input.inner.uniformStructure.tupleIndex a_in)))) ?_
  refine le_trans (Probability.eventProb_comp_le_of_fiber_card_const
    (fun a_in : input.inner.uniformStructure.A => input.inner.uniformStructure.tupleIndex a_in)
    (fun i => Q (geom.randomPoint i))
    (d := input.inner.uniformStructure.tupleMultiplicity)
    (fun i => input.inner.uniformStructure.tupleIndex_regular i)) ?_
  exact Probability.eventProb_comp_le_of_fiber_card_const
    (fun i : Fin input.inner.tupleCount => geom.randomPoint i) Q
    (d := geom.randomPointMultiplicity)
    (fun p => geom.randomPoint_regular p)

/-- **The `L^τ` (Hadamard-position) second-projection regularity.**  The map
`p ↦ (innerPointEquiv p).2` on inner source points has constant fibers: since
`innerPointEquiv` is a bijection onto `targetDomain.Point × (Fin extDeg → L)`, the
fiber over any `y` is in bijection with `targetDomain.Point` (the `.1` factor), so
its cardinality is the constant `|targetDomain.Point|`. -/
theorem section18_innerPositionProj_regular (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (y : Fin input.inner.source.extensionDegree → geom.L) :
    letI := geom.fintypeL
    letI := geom.decEqL
    Fintype.card {p : input.inner.sourceDomain.Point // (geom.innerPointEquiv p).2 = y}
      = Fintype.card input.outer.targetDomain.Point := by
  let := geom.fintypeL
  let := geom.decEqL
  refine Fintype.card_congr ?_
  refine
    { toFun := fun p => (geom.innerPointEquiv p.1).1
      invFun := fun x => ⟨geom.innerPointEquiv.symm (x, y), by simp⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨p, hp⟩
    apply Subtype.ext
    simp only
    rw [show (geom.innerPointEquiv p).1 = ((geom.innerPointEquiv p).1, y).1 from rfl]
    rw [← hp]
    simp
  · intro x
    simp

/-- **Composite of constant-fiber maps is constant-fiber.**  If `f : A → B` has every
fiber of size `d₁` and `g : B → C` has every fiber of size `d₂`, then `g ∘ f` has every
fiber of size `d₂·d₁` (a `Sigma`-fibration count: the `(g∘f)`-fiber over `c` is the
disjoint union, over the `d₂` elements `b` of the `g`-fiber, of the `d₁`-element
`f`-fibers).  This is the geometric primitive behind the satisfaction-step repeated-game
`hreg` (the inner left-vertex Hadamard-coordinate map `y` is a composite of three
constant-fiber maps). -/
theorem fintype_card_fiber_comp {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C]
    (f : A → B) (g : B → C) {d1 d2 : ℕ}
    (hf : ∀ b : B, Fintype.card {a : A // f a = b} = d1)
    (hg : ∀ c : C, Fintype.card {b : B // g b = c} = d2)
    (c : C) :
    Fintype.card {a : A // g (f a) = c} = d2 * d1 := by
  classical
  let e : {a : A // g (f a) = c} ≃ Σ b : {b : B // g b = c}, {a : A // f a = b.1} :=
    { toFun := fun a => ⟨⟨f a.1, a.2⟩, ⟨a.1, rfl⟩⟩
      invFun := fun s => ⟨s.2.1, by rw [s.2.2]; exact s.1.2⟩
      left_inv := fun a => rfl
      right_inv := fun s => by
        obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := s
        cases ha
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [hf, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_subtype, ← Fintype.card_subtype (p := fun b : B => g b = c)] at *
  rw [show Fintype.card {b : B // g b = c} = d2 from hg c]

/-- **The inner left-vertex Hadamard-coordinate map is constant-fiber** (the `hreg` of the
satisfaction-step repeated game: the repeated code is keyed by `a_in`,
each reading the Hadamard codeword at the collapsed coordinate `y(a_in)`).  The map
`y : A_in → V`, `a_in ↦ (innerPointEquiv (randomPoint (tupleIndex a_in))).2`, is the
composite of three constant-fiber maps — `tupleIndex` (fibers `tupleMultiplicity`),
`randomPoint` (fibers `randomPointMultiplicity`), and the `L^τ` second-projection
(`section18_innerPositionProj_regular`, fibers `|targetDomain.Point|`) — so by
`fintype_card_fiber_comp` (twice) its fibers all have the constant size
`|targetDomain.Point| · randomPointMultiplicity · tupleMultiplicity`.  This is what makes
`Position := A_in` a faithful Tree-Path game (its `relativeDistance` reduces to the
underlying Hadamard distance over `V`). -/
theorem section18_innerLeftPosition_regular (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (y : Fin input.inner.source.extensionDegree → geom.L) :
    letI := geom.fintypeL
    letI := geom.decEqL
    Fintype.card {a_in : input.inner.uniformStructure.A //
        (geom.innerPointEquiv (geom.randomPoint
          (input.inner.uniformStructure.tupleIndex a_in))).2 = y}
      = (Fintype.card input.outer.targetDomain.Point * geom.randomPointMultiplicity)
          * input.inner.uniformStructure.tupleMultiplicity := by
  classical
  let := geom.fintypeL
  let := geom.decEqL
  -- `y = (innerPosProj ∘ randomPoint) ∘ tupleIndex`; compose the two outer maps first.
  have hcomp1 : ∀ p : input.inner.sourceDomain.Point,
      Fintype.card {i : Fin input.inner.tupleCount //
          (geom.innerPointEquiv (geom.randomPoint i)).2 = (geom.innerPointEquiv p).2}
        = Fintype.card input.outer.targetDomain.Point * geom.randomPointMultiplicity := by
    intro p
    exact fintype_card_fiber_comp
      (f := fun i : Fin input.inner.tupleCount => geom.randomPoint i)
      (g := fun q : input.inner.sourceDomain.Point => (geom.innerPointEquiv q).2)
      (d1 := geom.randomPointMultiplicity)
      (d2 := Fintype.card input.outer.targetDomain.Point)
      (fun q => geom.randomPoint_regular q)
      (fun z => section18_innerPositionProj_regular input geom z)
      ((geom.innerPointEquiv p).2)
  -- Compose with `tupleIndex`.  The combined `g` is `i ↦ (innerPosProj (randomPoint i))`,
  -- and `hcomp1` (stated against an arbitrary `p`'s coordinate) gives its constant fibers.
  refine fintype_card_fiber_comp
    (f := fun a_in : input.inner.uniformStructure.A =>
      input.inner.uniformStructure.tupleIndex a_in)
    (g := fun i : Fin input.inner.tupleCount => (geom.innerPointEquiv (geom.randomPoint i)).2)
    (d1 := input.inner.uniformStructure.tupleMultiplicity)
    (d2 := Fintype.card input.outer.targetDomain.Point * geom.randomPointMultiplicity)
    (fun i => input.inner.uniformStructure.tupleIndex_regular i)
    ?_ y
  -- The `g`-fiber count over `y`: choose any `p` with `(innerPointEquiv p).2 = y`
  -- (exists since `innerPointEquiv` is surjective) and apply `hcomp1`.
  intro z
  obtain ⟨p0⟩ := geom.innerPointNonempty
  have := hcomp1 (geom.innerPointEquiv.symm ((geom.innerPointEquiv p0).1, z))
  simpa using this

/-- **Composed-level outer-closure bound** (the `V`-side of the §18 soundness cover).
For a fixed outer target right assignment `CBout`, the outer
list-decoding (`section18_outerSoundnessStep`) gives an outer message list such that,
for every outer target left assignment `CAout`, the **composed** `eventProb` of the
outer-closure event "the outer edge `e.1` is satisfied under `(CAout, CBout)` but reads
none of the messages" is `≤ outerSoundnessConstant·δ`.  Proved by composing
`section18_outerSoundnessStep` (the `e_out`-average bound) with
`section18_outerEventMarginal` (the `Sigma.fst` marginal pushing the `e_out`-only event
down from the outer edges).  The rest of the `V`-side bound is the choice of `CBout`/`CAout`
for the per-`(i₀,j₀)` outer-closure events (from `section18_satisfactionStep`'s tree-path),
the union over `(i₀,j₀)`, and the parameter setting `δ_out·l_in·l_in* = O(δ)`. -/
theorem section18_outerClosureBound (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CBout : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.B →
      input.outer.targetDomain.Decoded)
    {δ : ℝ}
    (hδout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤ δ)
    (hδ1 : δ < 1) :
    ∃ messages : List input.outer.sourceDomain.Decoded,
      (messages.length : ℝ) ≤
          (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.listMax.bound δ ∧
        ∀ CAout : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
            (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded,
          @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
              (section18ComposedGraph input geom tupleD).fintypeEdge
            (fun e =>
              (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
                  CAout CBout e.1 ∧
                ∀ f, f ∈ messages →
                  ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                      CAout CBout e.1 f)
            ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * δ := by
  classical
  obtain ⟨messages, hlen, hbound⟩ :=
    section18_outerSoundnessStep input (geom.outerTuple input tupleD) CBout hδout hδ1
  refine ⟨messages, hlen, fun CAout => ?_⟩
  exact le_trans
    (section18_outerEventMarginal input geom tupleD
      (fun e_out =>
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            CAout CBout e_out ∧
          ∀ f, f ∈ messages →
            ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                CAout CBout e_out f))
    (hbound CAout)

/-- **(1) The Prop-18.2 composed message list.**  For each of the `⌈l_in⌉₊` inner
list-decoded messages
`f_{·,i} := (listDecoder …).getD i`, run the outer soundness step on the outer
target assignment `b_out ↦ innerMsgToOuterTarget (f_{b_out,i})`, recover the outer
source message list, and transport each element into the composed domain.  The
flattened list has length `≤ l_in · l_out`. -/
noncomputable def section18ComposedMessages (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    (δ : ℝ)
    (hδout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤ δ)
    (hδ1 : δ < 1) :
    List geom.composedDomain.Decoded :=
  (List.range (section18InnerListLen input δ)).flatMap (fun i =>
    ((section18_outerSoundnessStep input (geom.outerTuple input tupleD)
        (fun b_out => geom.innerMsgToOuterTarget
          ((input.inner.uniformMaps.listDecoder (fun b_in => CB (b_out, b_in)) δ).getD i dflt))
        hδout hδ1).choose).map geom.messageTransport)

/-- **Generic list-sum bound**: a `range n`-indexed sum of `ℕ`-valued lengths,
each at most `B`, is at most `n · B` after the cast to `ℝ`. -/
theorem section18_listSum_le (n : ℕ) (g : ℕ → ℕ) (B : ℝ) (hg : ∀ i, (g i : ℝ) ≤ B) :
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

/-- **(2) The message-list length inequality** (`l_in · l_out`):
the ceiling-padded inner count times the outer list bound is at most the composed
list profile `(l_in + 1) · l_out`, using `⌈l_in⌉₊ ≤ l_in + 1` and `l_out ≥ 0`.
-/
theorem section18_listLen_product_le (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (section18InnerListLen input δ : ℝ) * (input.outer.quality.listMax.bound δ)
      ≤ (section18ComposedListMax input).bound δ := by
  have hin_nn : 0 ≤ input.inner.quality.listMax.bound δ :=
    le_of_lt (input.inner.quality.listMax.positive δ hδ0 hδ1)
  have hout_nn : 0 ≤ input.outer.quality.listMax.bound δ :=
    le_of_lt (input.outer.quality.listMax.positive δ hδ0 hδ1)
  have hceil : (section18InnerListLen input δ : ℝ)
      ≤ input.inner.quality.listMax.bound δ + 1 := by
    unfold section18InnerListLen
    exact le_of_lt (Nat.ceil_lt_add_one hin_nn)
  have := mul_le_mul_of_nonneg_right hceil hout_nn
  show (section18InnerListLen input δ : ℝ) * (input.outer.quality.listMax.bound δ)
      ≤ (input.inner.quality.listMax.bound δ + 1) * input.outer.quality.listMax.bound δ
  exact this

/-- **§9 δ_min domination** ("Set `δ_min` such that `δ_out ≥
δ_min,out`"): the composed `δ_min` dominates the outer reader's `δ_min`, so any
threshold `δ ≥ δ_min^◇` is admissible for the outer list-decoding step.  Proved
directly: the composed `δ_min = lemma181CompositionDeltaMin … c` is a nested `max`
whose second component is `(δ_min,out)^c`, and since `0 < c ≤ 1` (`c = 1/denom`,
`denom ≥ 16`) and `δ_min,out ∈ (0,1)`, we have `δ_min,out ≤ (δ_min,out)^c ≤
δ_min^◇ ≤ δ`. -/
theorem section18_outerDeltaMin_le (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    {δ : ℝ} (h : (section18ComposedQuality input).deltaMin ≤ δ) :
    (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤ δ := by
  rw [input.outer.output_quality_eq (geom.outerTuple input tupleD)]
  set x : ℝ := input.outer.quality.deltaMin with hx
  set c : ℝ := lemma181ExplicitExponent input.toLemma181Input with hc
  have hx0 : 0 < x := input.outer.quality.deltaMin_pos
  have hx1 : x ≤ 1 := le_of_lt input.outer.quality.deltaMin_lt_one
  have hden1 : (1 : ℝ) ≤ lemma181ExplicitExponentDenominator input.toLemma181Input := by
    have hOuter : 0 ≤ input.toLemma181Input.outer_list_polynomial.exponent :=
      input.toLemma181Input.outer_list_polynomial.exponent_nonneg
    have hInner : 0 ≤ input.toLemma181Input.inner_list_polynomial.exponent :=
      input.toLemma181Input.inner_list_polynomial.exponent_nonneg
    have htail : 0 ≤
        ((2 ^ input.toLemma181Input.outer.params.depth : ℕ) : ℝ) *
          (16 + input.toLemma181Input.inner_list_polynomial.exponent) := by
      positivity
    have hquad : 0 ≤ 2 * input.toLemma181Input.inner_list_polynomial.exponent ^ 2 := by positivity
    have hlin4 : 0 ≤ 4 * input.toLemma181Input.inner_list_polynomial.exponent := by positivity
    unfold lemma181ExplicitExponentDenominator
    nlinarith
  have hc1 : c ≤ 1 := by
    rw [hc]
    unfold lemma181ExplicitExponent
    rw [div_le_one (lemma181ExplicitExponentDenominator_pos input.toLemma181Input)]
    exact hden1
  have hstep3 : x ≤ x ^ c := by
    have hge : x ^ (1 : ℝ) ≤ x ^ c :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hc1
    rwa [Real.rpow_one] at hge
  have hstep4 : x ^ c ≤
      lemma181CompositionDeltaMin input.toLemma181Input c := by
    unfold lemma181CompositionDeltaMin
    -- The outer term B6, at position 4 of `max B1 (max B4 (max B5 (max B6 (max B7 B8))))`.
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    exact le_max_left _ _
  calc x ≤ x ^ c := hstep3
    _ ≤ lemma181CompositionDeltaMin input.toLemma181Input c := hstep4
    _ = (section18ComposedQuality input).deltaMin := rfl
    _ ≤ δ := h

/-- The queried-point tuple of `I(e_out) = ⟨left e_out, readerOmega (label e_out)⟩`,
the inner instance the §18 soundness fiber reduction runs on for the outer edge `e_out`. -/
def section18FiberTuple (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    Fin input.inner.tupleCount → Fin input.inner.tupleArity → input.inner.sourceDomain.Point :=
  section18QueriedPoints input geom tupleD
    ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
    (geom.readerOmega (geom.outerTuple input tupleD)
      ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out))

/-- **The projection-step (BAD₁) bound.**

For a fixed outer edge `e_out` and any inner left assignment `CAin`, the inner
reader's projection step yields a decoded message list whose complement bad event
(satisfied under `(CAin, CBin)` but reading none of the list) has probability
`≤ (geom.innerSoundnessConstant + 1)·δ`, **uniformly in the instance**, for every
inner right assignment `CBin`. -/
theorem section18_BAD1_bound (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (CAin : (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.graph.A →
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).SigmaA.Decoded)
    {δ : ℝ}
    (hδ : Real.sqrt
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).quality.deltaMin ≤ δ)
    (hδ1 : δ < 1) (hδ0 : 0 ≤ δ) :
    ∃ messages : List input.inner.sourceDomain.Decoded,
      (messages.length : ℝ) ≤
        (1 / δ) *
          (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).quality.listMax.bound
            (δ ^ (2 : ℕ)) ∧
        ∀ CBin : (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.graph.B →
            (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).SigmaB.Decoded,
          @Probability.eventProb
              (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.graph.Edge
              (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.graph.fintypeEdge
            (fun e =>
              (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.SatisfiesEdgeUnder
                  CAin CBin e ∧
                ∀ f, f ∈ messages →
                  ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.ReadsUnder
                      CAin CBin e f)
            ≤ (geom.innerSoundnessConstant + 1) * δ := by
  classical
  -- The raw projection step bound, with the instance's own soundness constant.
  obtain ⟨messages, hlen, hsound⟩ :=
    section18_projectionStep input (section18FiberTuple input geom tupleD e_out) CAin hδ hδ1
  refine ⟨messages, hlen, fun CBin => ?_⟩
  refine le_trans (hsound CBin) ?_
  -- `(section18InnerGeneric input t).soundnessConstant
  --    = (input.inner.instanceOf t).soundnessConstant` (rfl), dominated by `innerSoundnessConstant`.
  have hsc :
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).soundnessConstant
        ≤ geom.innerSoundnessConstant :=
    geom.inner_soundnessConstant_le (section18FiberTuple input geom tupleD e_out)
  have hmono :
      ((section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).soundnessConstant + 1)
        ≤ (geom.innerSoundnessConstant + 1) := by linarith
  exact mul_le_mul_of_nonneg_right hmono hδ0

/-- The induced inner **left** assignment for the fiber over `e_out`:
`C_{A_in,I}(a_in) := C_A(⟨a_out, a_in⟩)(ξ_out)` with `a_out = left e_out`, `ξ_out =
readerOmega(label e_out)`.  This is the `C_A` the projection step (Prop 18.3) runs on.
Its type lands in `(section18InnerGeneric input (fiberTuple e_out)).evalGraph.graph.A →
… .SigmaA.Decoded` because `.evalGraph.graph.A = input.inner.uniformStructure.A` by `rfl`. -/
def section18InducedInnerCA (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded) :
    (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.graph.A →
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).SigmaA.Decoded :=
  fun a_in =>
    section18RestrictSigmaA input
      (CA (((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out), a_in))
      (geom.readerOmega (geom.outerTuple input tupleD)
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out))

/-- The induced inner **right** assignment for the fiber over `e_out`:
`C_{B_in,b_out}(b_in) := C_B(⟨b_out, b_in⟩)` with `b_out = right e_out`. -/
def section18InducedInnerCB (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded) :
    (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.graph.B →
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).SigmaB.Decoded :=
  fun b_in =>
    CB (((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e_out), b_in)

/-- **The EA (projection-step) event bound at the induced inner assignments.**  This is the
`A`-event of the Prop-18.2 union cover, with its bound `≤ (innerSoundnessConstant + 1)·δ`.
It is used as the `A` of `eventProb_union3_le_of_bounds`, with
`δA := (innerSoundnessConstant + 1)·δ`. -/
theorem section18_EA_bound (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ}
    (hδ : Real.sqrt
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).quality.deltaMin ≤ δ)
    (hδ1 : δ < 1) (hδ0 : 0 ≤ δ) :
    ∃ messagesIn : List input.inner.sourceDomain.Decoded,
      (messagesIn.length : ℝ) ≤
        (1 / δ) *
          (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).quality.listMax.bound
            (δ ^ (2 : ℕ)) ∧
        @Probability.eventProb
            (section18InnerInstance input geom tupleD e_out).Edge
            (section18InnerInstance input geom tupleD e_out).fintypeEdge
          (fun e_in =>
            (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.SatisfiesEdgeUnder
                (section18InducedInnerCA input geom tupleD e_out CA)
                (section18InducedInnerCB input geom tupleD e_out CB) e_in ∧
              ∀ f, f ∈ messagesIn →
                ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.ReadsUnder
                    (section18InducedInnerCA input geom tupleD e_out CA)
                    (section18InducedInnerCB input geom tupleD e_out CB) e_in f)
          ≤ (geom.innerSoundnessConstant + 1) * δ := by
  obtain ⟨messagesIn, hlen, hsound⟩ :=
    section18_BAD1_bound input geom tupleD e_out
      (section18InducedInnerCA input geom tupleD e_out CA) hδ hδ1 hδ0
  exact ⟨messagesIn, hlen, hsound (section18InducedInnerCB input geom tupleD e_out CB)⟩

/-- **Tuple-general form of `section18_innerSqrtDeltaMin_le`** (the inner `δ_min` is the inner
algorithm's `quality.deltaMin`, independent of the queried tuple — `output_quality_eq`).  This lets
the per-leaf `(a_out, ξ_out)`-keyed projection list reuse the same admissibility bound as the
`e_out`-keyed one. -/
theorem section18_innerSqrtDeltaMin_le_tuple (input : Section18CompositionInput)
    (tuple_in : Fin input.inner.tupleCount → Fin input.inner.tupleArity →
      input.inner.sourceDomain.Point)
    {δ : ℝ} (h : (section18ComposedQuality input).deltaMin ≤ δ) :
    Real.sqrt (section18InnerGeneric input tuple_in).quality.deltaMin ≤ δ := by
  -- The inner generic `δ_min` is the inner algorithm's `quality.deltaMin` (rfl + output_quality_eq).
  have hkey : (section18InnerGeneric input tuple_in).quality.deltaMin
      = input.inner.quality.deltaMin := by
    show (input.inner.instanceOf tuple_in).quality.deltaMin = input.inner.quality.deltaMin
    rw [input.inner.output_quality_eq tuple_in]
  rw [hkey]
  set y : ℝ := input.inner.quality.deltaMin with hy
  set c : ℝ := lemma181ExplicitExponent input.toLemma181Input with hc
  have hy0 : 0 < y := input.inner.quality.deltaMin_pos
  have hy1 : y ≤ 1 := le_of_lt input.inner.quality.deltaMin_lt_one
  -- The denominator is `≥ 16`, in particular `≥ 2`.
  have hden2 : (2 : ℝ) ≤ lemma181ExplicitExponentDenominator input.toLemma181Input := by
    have hOuter : 0 ≤ input.toLemma181Input.outer_list_polynomial.exponent :=
      input.toLemma181Input.outer_list_polynomial.exponent_nonneg
    have hInner : 0 ≤ input.toLemma181Input.inner_list_polynomial.exponent :=
      input.toLemma181Input.inner_list_polynomial.exponent_nonneg
    have htail : 0 ≤
        ((2 ^ input.toLemma181Input.outer.params.depth : ℕ) : ℝ) *
          (16 + input.toLemma181Input.inner_list_polynomial.exponent) := by
      positivity
    have hquad : 0 ≤ 2 * input.toLemma181Input.inner_list_polynomial.exponent ^ 2 := by positivity
    have hlin4 : 0 ≤ 4 * input.toLemma181Input.inner_list_polynomial.exponent := by positivity
    unfold lemma181ExplicitExponentDenominator
    nlinarith
  -- Hence `c = 1/denom ≤ 1/2`.
  have hc_half : c ≤ (1 / 2 : ℝ) := by
    rw [hc]
    unfold lemma181ExplicitExponent
    rw [div_le_iff₀ (lemma181ExplicitExponentDenominator_pos input.toLemma181Input)]
    nlinarith
  have hsqrt_eq : Real.sqrt y = y ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
  -- `y ^ (1/2) ≤ y ^ c` since `0 < y ≤ 1` and `c ≤ 1/2`.
  have hstep3 : y ^ ((1 : ℝ) / 2) ≤ y ^ c :=
    Real.rpow_le_rpow_of_exponent_ge hy0 hy1 hc_half
  -- `y ^ c` is the second `max` component of the composed `δ_min`
  -- (after the leading inner-threshold smallness component).
  have hstep4 : y ^ c ≤ lemma181CompositionDeltaMin input.toLemma181Input c := by
    unfold lemma181CompositionDeltaMin
    -- The inner term B5, at position 3 of `max B1 (max B4 (max B5 …))`.
    exact le_trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)
  calc Real.sqrt y = y ^ ((1 : ℝ) / 2) := hsqrt_eq
    _ ≤ y ^ c := hstep3
    _ ≤ lemma181CompositionDeltaMin input.toLemma181Input c := hstep4
    _ = (section18ComposedQuality input).deltaMin := rfl
    _ ≤ δ := h

/-- The `e_out`-keyed admissibility bound (delegates to the tuple-general
`section18_innerSqrtDeltaMin_le_tuple` at the fiber tuple of `e_out`). -/
theorem section18_innerSqrtDeltaMin_le (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    {δ : ℝ} (h : (section18ComposedQuality input).deltaMin ≤ δ) :
    Real.sqrt (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).quality.deltaMin ≤ δ :=
  section18_innerSqrtDeltaMin_le_tuple input (section18FiberTuple input geom tupleD e_out) h

/-- **The per-leaf `(a_out, ξ_out)`-keyed A-side projection list** (the paper's
`f_{a_out, ξ_out, ·}` = `σ_{a_out, j}`): the projection-step list-decoding for the inner fiber at
the queried points of `(a_out, ξ_out)` under the induced inner left assignment
`a_in ↦ section18RestrictSigmaA (CA ⟨a_out, a_in⟩) ξ_out`.  It is the `CB`-independent witness
from `section18_projectionStep` (`CB` enters only the per-`CB` bad-event bound, after the list
is fixed), so it depends only on `(a_out, ξ_out)`: the per-leaf commitment `σ_{a_out, j}` of
the §18.4 path prover. -/
noncomputable def section18ProjListPerLeaf (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
    (ξ_out : input.outerTree.Omega) :
    List input.inner.sourceDomain.Decoded :=
  (section18_projectionStep input (section18QueriedPoints input geom tupleD a_out ξ_out)
    (fun a_in => section18RestrictSigmaA input (CA (a_out, a_in)) ξ_out)
    (section18_innerSqrtDeltaMin_le_tuple input
      (section18QueriedPoints input geom tupleD a_out ξ_out) hδ) hδ1).choose

/-- Spec of the per-leaf A-side list (the `section18_projectionStep` guarantee, on the
CB-independent list): length `≤ (1/δ)·l_max,in(δ²)`, and for every inner right assignment `CB` the
projection bad event (satisfied but reading none of the list) has mass `≤ (soundnessConstant + 1)·δ`. -/
theorem section18ProjListPerLeaf_spec (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
    (ξ_out : input.outerTree.Omega) :
    ((section18ProjListPerLeaf input geom tupleD CA hδ hδ1 a_out ξ_out).length : ℝ) ≤
        (1 / δ) *
          (section18InnerGeneric input
              (section18QueriedPoints input geom tupleD a_out ξ_out)).quality.listMax.bound
            (δ ^ (2 : ℕ)) ∧
      ∀ CB : (section18InnerGeneric input
            (section18QueriedPoints input geom tupleD a_out ξ_out)).evalGraph.graph.B →
          (section18InnerGeneric input
            (section18QueriedPoints input geom tupleD a_out ξ_out)).SigmaB.Decoded,
        @Probability.eventProb
            (section18InnerGeneric input
              (section18QueriedPoints input geom tupleD a_out ξ_out)).evalGraph.graph.Edge
            (section18InnerGeneric input
              (section18QueriedPoints input geom tupleD a_out ξ_out)).evalGraph.graph.fintypeEdge
          (fun e =>
            (section18InnerGeneric input
                  (section18QueriedPoints input geom tupleD a_out ξ_out)).evalGraph.SatisfiesEdgeUnder
                (fun a_in => section18RestrictSigmaA input (CA (a_out, a_in)) ξ_out) CB e ∧
              ∀ f, f ∈ section18ProjListPerLeaf input geom tupleD CA hδ hδ1 a_out ξ_out →
                ¬ (section18InnerGeneric input
                      (section18QueriedPoints input geom tupleD a_out ξ_out)).evalGraph.ReadsUnder
                    (fun a_in => section18RestrictSigmaA input (CA (a_out, a_in)) ξ_out) CB e f)
          ≤ ((section18InnerGeneric input
                (section18QueriedPoints input geom tupleD a_out ξ_out)).soundnessConstant + 1) * δ :=
  (section18_projectionStep input (section18QueriedPoints input geom tupleD a_out ξ_out)
    (fun a_in => section18RestrictSigmaA input (CA (a_out, a_in)) ξ_out)
    (section18_innerSqrtDeltaMin_le_tuple input
      (section18QueriedPoints input geom tupleD a_out ξ_out) hδ) hδ1).choose_spec

/-- **The canonical projection-step candidate list** for the fiber over `e_out`
(the paper's `f_{a_out,ξ_out,·}`): the per-leaf list `section18ProjListPerLeaf` at
`(left e_out, readerOmega (label e_out))`, a `section18_projectionStep` witness (Prop 18.3 /
BAD₁) that does not depend on `CB`, so the BAD₂ event can name it. -/
noncomputable def section18ProjList (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    List input.inner.sourceDomain.Decoded :=
  -- The `(a_out, ξ_out)`-keyed per-leaf list at the endpoints of `e_out`; it does not depend
  -- on `CB`, so the same list serves every inner right assignment.
  section18ProjListPerLeaf input geom tupleD CA hδ hδ1
    ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
    (geom.readerOmega (geom.outerTuple input tupleD)
      ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out))

/-- **Specification of the canonical projection list** (the `section18ProjListPerLeaf` guarantee
for `section18ProjList`): its length is `≤ (1/δ)·l_max,in(δ²)`, and the projection-step
bad event (satisfied under the induced inner assignments but reading none of the list) has
mass `≤ (innerSoundnessConstant + 1)·δ`. -/
theorem section18ProjList_spec (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) ≤
        (1 / δ) *
          (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).quality.listMax.bound
            (δ ^ (2 : ℕ)) ∧
      @Probability.eventProb
          (section18InnerInstance input geom tupleD e_out).Edge
          (section18InnerInstance input geom tupleD e_out).fintypeEdge
        (fun e_in =>
          (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.SatisfiesEdgeUnder
              (section18InducedInnerCA input geom tupleD e_out CA)
              (section18InducedInnerCB input geom tupleD e_out CB) e_in ∧
            ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e_out →
              ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.ReadsUnder
                  (section18InducedInnerCA input geom tupleD e_out CA)
                  (section18InducedInnerCB input geom tupleD e_out CB) e_in f)
          ≤ (geom.innerSoundnessConstant + 1) * δ := by
  -- `section18ProjList = section18ProjListPerLeaf (left e_out) (readerOmega(label e_out))` (def),
  -- so its spec is the per-leaf spec at the induced `CB`, with the instance soundnessConstant
  -- dominated by `geom.innerSoundnessConstant`.  The eventProb/listMax types coincide because
  -- `section18FiberTuple e_out = section18QueriedPoints (left e_out) (readerOmega(label e_out))`.
  obtain ⟨hlen, hsound⟩ := section18ProjListPerLeaf_spec input geom tupleD CA hδ hδ1
    ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
    (geom.readerOmega (geom.outerTuple input tupleD)
      ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out))
  refine ⟨hlen, le_trans (hsound (section18InducedInnerCB input geom tupleD e_out CB)) ?_⟩
  have hsc : (section18InnerGeneric input
        (section18QueriedPoints input geom tupleD
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
          (geom.readerOmega (geom.outerTuple input tupleD)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label
              e_out)))).soundnessConstant
      ≤ geom.innerSoundnessConstant :=
    geom.inner_soundnessConstant_le
      (section18QueriedPoints input geom tupleD
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
        (geom.readerOmega (geom.outerTuple input tupleD)
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out)))
  exact mul_le_mul_of_nonneg_right (by linarith)
    (le_of_lt (lt_of_lt_of_le (section18ComposedQuality input).deltaMin_pos hδ))


/-- **Per-edge `l'_in` upper bound as a δ-only nat** (the divisor for the inner threshold).
`l'_in(δ) := ⌈(1/δ)·l_max,in(δ²)⌉₊`.  This is the δ-only ceiling of the
`section18ProjList_spec.1` upper bound, independent of `CA`/`CB`/`e_out` — exactly as
`section18InnerListLen` is the δ-only ceiling of the inner list-decoder length.  We use it
as the inner-threshold divisor so that `l'_in · δ_in ≤ δ` holds for all edges. -/
def section18ProjLenBound (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (δ : ℝ)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) : ℕ :=
  ⌈(1 / δ) *
    (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).quality.listMax.bound
      (δ ^ (2 : ℕ))⌉₊

/-- The projection-list length is `≤ section18ProjLenBound` (real cast).
This is `section18ProjList_spec.1` post-composed with `Nat.le_ceil`. -/
theorem section18ProjList_len_le_bound (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) ≤
      (section18ProjLenBound input geom tupleD δ e_out : ℝ) := by
  have hspec := (section18ProjList_spec input geom tupleD CA CB hδ hδ1 e_out).1
  refine le_trans hspec ?_
  exact Nat.le_ceil _

/-- **The §18 inner threshold** (paper: "set δ_in such that l'_in·δ_in ≤ δ"), the U-side
analogue of `section18OuterThreshold`.  Per outer edge it divides `δ` by `l'_in(δ)+1`, so
`l'_in · δ_in ≤ δ` holds by the absorption below, mirroring
`section18OuterThreshold_absorption`. -/
def section18InnerThreshold (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (δ : ℝ)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) : ℝ :=
  δ / ((section18ProjLenBound input geom tupleD δ e_out : ℝ) + 1)

theorem section18InnerThreshold_pos (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    {δ : ℝ} (hδ0 : 0 < δ)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    0 < section18InnerThreshold input geom tupleD δ e_out := by
  unfold section18InnerThreshold
  have hden : (0 : ℝ) < (section18ProjLenBound input geom tupleD δ e_out : ℝ) + 1 := by positivity
  exact div_pos hδ0 hden

theorem section18InnerThreshold_lt_one (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    section18InnerThreshold input geom tupleD δ e_out < 1 := by
  unfold section18InnerThreshold
  have hcast : (0 : ℝ) ≤ (section18ProjLenBound input geom tupleD δ e_out : ℝ) := Nat.cast_nonneg _
  have hden : (1 : ℝ) ≤ (section18ProjLenBound input geom tupleD δ e_out : ℝ) + 1 := by linarith
  have hle : δ / ((section18ProjLenBound input geom tupleD δ e_out : ℝ) + 1) ≤ δ :=
    div_le_self (le_of_lt hδ0) hden
  linarith

/-- **The inner reabsorption** (the `l'_in` slice):
`l'_in · δ_in ≤ δ`, which holds because `δ_in = δ/(l'_in+1)`.  This is the U-side analogue of
`section18OuterThreshold_absorption`; it gives `habs2` at the separate inner
threshold `δ_in` (with `δin = δ` the corresponding inequality is false in general). -/
theorem section18InnerThreshold_absorption (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    {δ : ℝ} (hδ0 : 0 < δ)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    (section18ProjLenBound input geom tupleD δ e_out : ℝ) *
        section18InnerThreshold input geom tupleD δ e_out ≤ δ := by
  unfold section18InnerThreshold
  set n : ℝ := (section18ProjLenBound input geom tupleD δ e_out : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hden : (0 : ℝ) < n + 1 := by linarith
  have hrw : n * (δ / (n + 1)) = δ * (n / (n + 1)) := by ring
  rw [hrw]
  have hfrac : n / (n + 1) ≤ 1 := by rw [div_le_one hden]; linarith
  calc δ * (n / (n + 1)) ≤ δ * 1 := mul_le_mul_of_nonneg_left hfrac (le_of_lt hδ0)
    _ = δ := mul_one δ

/-- **The scaled inner threshold** `δ_in = δ / ((l'_in + 1)·(innerSC + 1))`.  At the unscaled
threshold `section18InnerThreshold` the absorption `projList.length · (innerSC · δ_in) ≤ δ`
needs `innerSoundnessConstant ≤ 1`; folding `innerSC` into the divisor removes that
assumption (`section18_habs2_atInnerThreshold`). -/
def section18InnerThresholdScaled (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (δ : ℝ)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) : ℝ :=
  δ / (((section18ProjLenBound input geom tupleD δ e_out : ℝ) + 1)
        * (geom.innerSoundnessConstant + 1))

theorem section18InnerThresholdScaled_pos (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    {δ : ℝ} (hδ0 : 0 < δ)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    0 < section18InnerThresholdScaled input geom tupleD δ e_out := by
  unfold section18InnerThresholdScaled
  have hsc : (0 : ℝ) ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
  have hden : (0 : ℝ) < ((section18ProjLenBound input geom tupleD δ e_out : ℝ) + 1)
        * (geom.innerSoundnessConstant + 1) := by positivity
  exact div_pos hδ0 hden

/-- **`habs2` at the scaled inner threshold**, the U-side absorption:
`projList.length · (innerSoundnessConstant · δ_in) ≤ δ` where
`δ_in = δ / ((l'_in+1)·(innerSC+1))`.  This folds the `innerSoundnessConstant` factor into the
divisor (paper: "set δ_in such that l'_in·δ_in ≤ δ", with the O(·) constant absorbed), so
no assumption `innerSC ≤ 1` is needed.  This supplies the `habs2` hypothesis of
`section18_hEB'` at the separate threshold. -/
theorem section18_habs2_atInnerThreshold (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
        (geom.innerSoundnessConstant *
          section18InnerThresholdScaled input geom tupleD δ e_out) ≤ δ := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (section18ComposedQuality input).deltaMin_pos hδ
  set L : ℝ := ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) with hLdef
  set N : ℝ := (section18ProjLenBound input geom tupleD δ e_out : ℝ) with hN
  have hLN : L ≤ N := section18ProjList_len_le_bound input geom tupleD CA CB hδ hδ1 e_out
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hsc0 : 0 ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
  have hden : (0 : ℝ) < (N + 1) * (geom.innerSoundnessConstant + 1) := by positivity
  -- Rewrite δ_in and reduce to N·innerSC ≤ (N+1)·(innerSC+1).
  have hδinScaled : section18InnerThresholdScaled input geom tupleD δ e_out
      = δ / ((N + 1) * (geom.innerSoundnessConstant + 1)) := by
    unfold section18InnerThresholdScaled; rw [hN]
  rw [hδinScaled]
  -- L · (innerSC · (δ / D)) = (L·innerSC/D) · δ ≤ δ  iff  L·innerSC ≤ D = (N+1)(innerSC+1).
  have key : L * geom.innerSoundnessConstant ≤ (N + 1) * (geom.innerSoundnessConstant + 1) := by
    have h1 : L * geom.innerSoundnessConstant ≤ N * geom.innerSoundnessConstant :=
      mul_le_mul_of_nonneg_right hLN hsc0
    have h2 : N * geom.innerSoundnessConstant ≤ (N + 1) * (geom.innerSoundnessConstant + 1) := by
      nlinarith [hN0, hsc0]
    linarith
  -- L · (innerSC · (δ/D)) = (L·innerSC/D)·δ, and L·innerSC/D ≤ 1 by `key`.
  have hrw : L * (geom.innerSoundnessConstant * (δ / ((N + 1) * (geom.innerSoundnessConstant + 1))))
      = (L * geom.innerSoundnessConstant / ((N + 1) * (geom.innerSoundnessConstant + 1))) * δ := by
    field_simp
  rw [hrw]
  have hfrac : L * geom.innerSoundnessConstant / ((N + 1) * (geom.innerSoundnessConstant + 1)) ≤ 1 := by
    rw [div_le_one hden]; exact key
  calc (L * geom.innerSoundnessConstant / ((N + 1) * (geom.innerSoundnessConstant + 1))) * δ
      ≤ 1 * δ := mul_le_mul_of_nonneg_right hfrac (le_of_lt hδ0)
    _ = δ := one_mul δ
/-- `projList.length` is at most the global bound (uniform over edges via `output_quality_eq`). -/
theorem section18ProjList_len_le_global (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) ≤
      (section18ProjLenBoundGlobal input δ : ℝ) := by
  have hspec := (section18ProjList_spec input geom tupleD CA CB hδ hδ1 e_out).1
  have hq : (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).quality.listMax.bound
        (δ ^ (2 : ℕ))
      = input.inner.quality.listMax.bound (δ ^ (2 : ℕ)) := by
    rw [show (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).quality
        = (input.inner.instanceOf (section18FiberTuple input geom tupleD e_out)).quality from rfl,
      input.inner.output_quality_eq (section18FiberTuple input geom tupleD e_out)]
  rw [hq] at hspec
  exact le_trans hspec (Nat.le_ceil _)

/-- Global inner threshold δ_in (paper: l'_in·δ_in ≤ δ; scaled by innerSC+1 so `habs2`
holds with no `innerSC ≤ 1` assumption).  Mirror of `section18OuterThreshold`. -/
def section18InnerThresholdG (input : Section18CompositionInput) (geom : Section18Geometry input)
    (δ : ℝ) : ℝ :=
  δ / (((section18ProjLenBoundGlobal input δ : ℝ) + 1) * (geom.innerSoundnessConstant + 1))

theorem section18InnerThresholdG_pos (input : Section18CompositionInput) (geom : Section18Geometry input)
    {δ : ℝ} (hδ0 : 0 < δ) : 0 < section18InnerThresholdG input geom δ := by
  unfold section18InnerThresholdG
  have : (0:ℝ) ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
  have hden : (0:ℝ) < ((section18ProjLenBoundGlobal input δ : ℝ) + 1) * (geom.innerSoundnessConstant + 1) := by
    positivity
  exact div_pos hδ0 hden

/-- **`habs2` at the global inner threshold**: `projList.length · (innerSC · δ_in) ≤ δ` with
`δ_in = section18InnerThresholdG input geom δ = δ / ((l'_in + 1)·(innerSC + 1))`, for every outer
edge `e_out`. -/
theorem section18_habs2_global (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
        (geom.innerSoundnessConstant * section18InnerThresholdG input geom δ) ≤ δ := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (section18ComposedQuality input).deltaMin_pos hδ
  set L : ℝ := ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ)
  set N : ℝ := (section18ProjLenBoundGlobal input δ : ℝ) with hN
  have hLN : L ≤ N := section18ProjList_len_le_global input geom tupleD CA CB hδ hδ1 e_out
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hsc0 : 0 ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
  have hden : (0:ℝ) < (N + 1) * (geom.innerSoundnessConstant + 1) := by positivity
  have hrw : section18InnerThresholdG input geom δ = δ / ((N + 1) * (geom.innerSoundnessConstant + 1)) := by
    unfold section18InnerThresholdG; rw [hN]
  rw [hrw]
  have key : L * geom.innerSoundnessConstant ≤ (N + 1) * (geom.innerSoundnessConstant + 1) := by
    have h1 : L * geom.innerSoundnessConstant ≤ N * geom.innerSoundnessConstant :=
      mul_le_mul_of_nonneg_right hLN hsc0
    nlinarith [hN0, hsc0]
  have hfield : L * (geom.innerSoundnessConstant * (δ / ((N + 1) * (geom.innerSoundnessConstant + 1))))
      = (L * geom.innerSoundnessConstant / ((N + 1) * (geom.innerSoundnessConstant + 1))) * δ := by
    field_simp
  rw [hfield]
  have hfrac : L * geom.innerSoundnessConstant / ((N + 1) * (geom.innerSoundnessConstant + 1)) ≤ 1 := by
    rw [div_le_one hden]; exact key
  calc (L * geom.innerSoundnessConstant / ((N + 1) * (geom.innerSoundnessConstant + 1))) * δ
      ≤ 1 * δ := mul_le_mul_of_nonneg_right hfrac (le_of_lt hδ0)
    _ = δ := one_mul δ
/-- The inner tuple slot of the random queried point ⟨x,y⟩ (paper step 2): the
`Sum.inr` block of `section18SlotEquiv`. -/
def section18RandomSlot (input : Section18CompositionInput) : Fin input.inner.tupleArity :=
  (section18SlotEquiv input).symm (Sum.inr 0)

/-- The random queried point at inner edge `e_in` of the fiber over `e_out`: `randomPoint` of the
left vertex's tuple index. -/
def section18RandomPointAt (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (e_in : (section18InnerInstance input geom tupleD e_out).Edge) :
    input.inner.sourceDomain.Point :=
  geom.randomPoint (input.inner.uniformStructure.tupleIndex
    ((section18InnerInstance input geom tupleD e_out).left e_in))

/--
The Section 17 Tree-Path position sampled by a composed edge.

For `e = ⟨e_out,e_in⟩`, this is the `L^τ` coordinate of the random queried point
attached to the inner left endpoint of `e_in`.  This is the `y` sampled in the paper
before testing whether the path prover's leaf answer is explained by one of
the extracted node assignments.
-/
def section18TreePathPositionAt (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (e : section18ComposedEdge input geom tupleD) :
    Fin input.inner.source.extensionDegree → geom.L :=
  (geom.innerPointEquiv (section18RandomPointAt input geom tupleD e.1 e.2)).2

/-- **Inner Hadamard-position marginal** (the position half of the §18.4(b) joint
pushforward).  For a predicate `Q` on Hadamard positions
`Fin extensionDegree → L`, the inner `eventProb` of `Q` at the sampled Tree-Path
position of the fiber over `e_out` is at most the uniform `eventProb` of `Q` over
the position space.  Composes `section18_randomPointMarginal` (edge → random queried
point) with `section18_innerPositionProj_regular` (point → its `L^τ` coordinate,
the constant `|targetDomain.Point|` fibers of `innerPointEquiv.2`). -/
theorem section18_innerPositionMarginal (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (Q : (Fin input.inner.source.extensionDegree → geom.L) → Prop) [DecidablePred Q] :
    letI := geom.fintypeL
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      (fun e_in => Q (section18TreePathPositionAt input geom tupleD ⟨e_out, e_in⟩))
      ≤ Probability.eventProb Q := by
  classical
  let := geom.fintypeL
  let := geom.decEqL
  have hpos : ∀ e_in : (section18InnerInstance input geom tupleD e_out).Edge,
      section18TreePathPositionAt input geom tupleD ⟨e_out, e_in⟩
        = (geom.innerPointEquiv (geom.randomPoint (input.inner.uniformStructure.tupleIndex
            ((section18InnerInstance input geom tupleD e_out).left e_in)))).2 := by
    intro e_in; rfl
  simp only [hpos]
  refine le_trans (section18_randomPointMarginal input geom tupleD e_out
    (fun p => Q (geom.innerPointEquiv p).2)) ?_
  exact Probability.eventProb_comp_le_of_fiber_card_const
    (fun p : input.inner.sourceDomain.Point => (geom.innerPointEquiv p).2) Q
    (d := Fintype.card input.outer.targetDomain.Point)
    (fun y => section18_innerPositionProj_regular input geom y)

/--
The Section 17 Tree-Path leaf sampled by an outer edge.

The outer graph label of `e_out` is first transported to the reader label
`Ω_out`, then to the corresponding leaf of the outer satisfiability tree.  This is the
leaf whose path answers are checked by Proposition 17 in the proof of Proposition 18.4.
-/
def section18TreePathLeafAt (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    (input.outerTree.treeShape (geom.outerTuple input tupleD)
      ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)).Leaf :=
  input.outerTree.omegaToLeaf (geom.outerTuple input tupleD)
    ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
    (geom.readerOmega (geom.outerTuple input tupleD)
      ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out))

/-- **Outer Tree-Path leaf-fiber regularity** (the leaf half of the §18.4(b) joint
pushforward, Def 7.5(1)+(2) labeling).  For a fixed outer left vertex `a_out`, the
leaf map `e_out ↦ omegaToLeaf a_out (readerOmega (label e_out))` on the outgoing
edges of `a_out` has constant fibers of size `outLabelMultiplicity` over every tree
leaf `ℓ`.  Combines `omegaToLeaf_injective` + `outerTree_omegaToLeafSurj` (so
`omegaToLeaf a_out` is a bijection `Ω ≃ Leaf`, hence every leaf has a unique reader
preimage `ξ`) with `outLabelFiber_card` (each reader label `ξ` is carried by exactly
`outLabelMultiplicity` outgoing edges of `a_out`). -/
theorem section18_leafFiber_card (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
    (ℓ : (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf) :
    let : DecidableEq (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf :=
      Classical.decEq _
    Fintype.card {e_out : {e : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge //
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e = a_out} //
        input.outerTree.omegaToLeaf (geom.outerTuple input tupleD) a_out
          (geom.readerOmega (geom.outerTuple input tupleD)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out.1))
          = ℓ}
      = input.outerTree.outLabelMultiplicity := by
  classical
  -- `omegaToLeaf a_out` is injective (Def 7.5(1)) and surjective (`outerTree_omegaToLeafSurj`
  -- composed with `readerOmega` surjectivity), so it is a bijection: the unique `ξ` with
  -- `omegaToLeaf a_out ξ = ℓ` exists.
  obtain ⟨ω, hω⟩ := input.outerTree_omegaToLeafSurj (geom.outerTuple input tupleD) a_out ℓ
  set ξ := geom.readerOmega (geom.outerTuple input tupleD) ω with hξ
  have hξℓ : input.outerTree.omegaToLeaf (geom.outerTuple input tupleD) a_out ξ = ℓ := hω
  -- The leaf-fiber over `ℓ` equals the reader-label-fiber over `ξ` (by injectivity of
  -- `omegaToLeaf a_out`), whose card is `outLabelMultiplicity` (Def 7.5(2)).
  have hcong : {e_out : {e : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge //
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e = a_out} //
        input.outerTree.omegaToLeaf (geom.outerTuple input tupleD) a_out
          (geom.readerOmega (geom.outerTuple input tupleD)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out.1))
          = ℓ}
      ≃ {e_out : {e : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge //
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e = a_out} //
        geom.readerOmega (geom.outerTuple input tupleD)
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out.1)
          = ξ} := by
    apply Equiv.subtypeEquivRight
    intro e_out
    constructor
    · intro h
      exact input.outerTree.omegaToLeaf_injective (geom.outerTuple input tupleD) a_out (h.trans hξℓ.symm)
    · intro h
      rw [h]; exact hξℓ
  exact (Fintype.card_congr hcong).trans
    (input.outerTree.outLabelFiber_card (geom.outerTuple input tupleD) a_out ξ)

/-- **The composed-subtype leaf sample** (transport-free, written with `a_out`
directly).  For a composed edge `x` in the `left = a_out` fiber, its sampled outer
Tree-Path leaf, typed at `a_out`'s tree shape. -/
def section18ComposedLeafSample (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
    (x : {e : section18ComposedEdge input geom tupleD //
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1 = a_out}) :
    (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf :=
  input.outerTree.omegaToLeaf (geom.outerTuple input tupleD) a_out
    (geom.readerOmega (geom.outerTuple input tupleD)
      ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label x.1.1))

/-- **Composed-subtype leaf fiber card** (constant).  Over the `left = a_out` fiber,
the leaf sample has constant fibers of size `outLabelMultiplicity · (|A_in|·degLeft)`:
the outer leaf fiber (`section18_leafFiber_card`, size `outLabelMultiplicity`) times the
per-`e_out` inner edge count (`section18_innerEdgeCard`, `|A_in|·degLeft`). -/
theorem section18_composedLeafFiber_card (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
    (ℓ : (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf) :
    letI : Fintype (section18ComposedEdge input geom tupleD) :=
      (section18ComposedGraph input geom tupleD).fintypeEdge
    let : DecidableEq (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf :=
      Classical.decEq _
    Fintype.card {x : {e : section18ComposedEdge input geom tupleD //
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1 = a_out} //
        section18ComposedLeafSample input geom tupleD a_out x = ℓ}
      = input.outerTree.outLabelMultiplicity *
          (Fintype.card input.inner.uniformStructure.A * input.inner.params.degLeft) := by
  classical
  let : ∀ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
      Fintype (section18InnerInstance input geom tupleD e_out).Edge :=
    fun e_out => (section18InnerInstance input geom tupleD e_out).fintypeEdge
  let : Fintype (section18ComposedEdge input geom tupleD) :=
    (section18ComposedGraph input geom tupleD).fintypeEdge
  -- Reassociate: a composed edge in the `left = a_out` leaf-`ℓ` fiber is a pair of an
  -- outer edge `e_out` (with `left = a_out`, leaf `= ℓ`) and an inner edge of `e_out`.
  let E : {x : {e : section18ComposedEdge input geom tupleD //
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1 = a_out} //
        section18ComposedLeafSample input geom tupleD a_out x = ℓ}
      ≃ Σ eo : {e_out : {e : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge //
            (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e = a_out} //
          input.outerTree.omegaToLeaf (geom.outerTuple input tupleD) a_out
            (geom.readerOmega (geom.outerTuple input tupleD)
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out.1))
            = ℓ},
          (section18InnerInstance input geom tupleD eo.1.1).Edge :=
    { toFun := fun x => ⟨⟨⟨x.1.1.1, x.1.2⟩, x.2⟩, x.1.1.2⟩
      invFun := fun s => ⟨⟨⟨s.1.1.1, s.2⟩, s.1.1.2⟩, s.1.2⟩
      left_inv := fun x => rfl
      right_inv := fun s => rfl }
  refine (Fintype.card_congr E).trans ?_
  rw [Fintype.card_sigma]
  have hinner : ∀ eo : {e_out : {e : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge //
            (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e = a_out} //
          input.outerTree.omegaToLeaf (geom.outerTuple input tupleD) a_out
            (geom.readerOmega (geom.outerTuple input tupleD)
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out.1))
            = ℓ},
      Fintype.card (section18InnerInstance input geom tupleD eo.1.1).Edge
        = Fintype.card input.inner.uniformStructure.A * input.inner.params.degLeft :=
    fun eo => section18_innerEdgeCard input geom tupleD eo.1.1
  rw [Finset.sum_congr rfl (fun eo _ => hinner eo), Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  congr 1
  exact section18_leafFiber_card input geom tupleD a_out ℓ

/-- **Within-leaf-fiber position marginal.**  For a fixed leaf `ℓ`, restricted to the
composed `left = a_out` edges whose sampled leaf is `ℓ`, the conditional `eventProb`
of a position predicate at the sampled Tree-Path position is at most the uniform
position `eventProb`.  Reassociates the leaf-fiber as a `Σ` over the (leaf-pinned) outer
edges of inner edges, then averages the per-`e_out` position marginals
(`section18_innerPositionMarginal`) via `section18_eventProb_sigma_le_of_fiber`. -/
theorem section18_composedLeafFiber_positionMarginal (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
    (ℓ : (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf)
    (Q : (Fin input.inner.source.extensionDegree → geom.L) → Prop) [DecidablePred Q] :
    letI := geom.fintypeL
    letI : Fintype (section18ComposedEdge input geom tupleD) :=
      (section18ComposedGraph input geom tupleD).fintypeEdge
    let : DecidableEq (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf :=
      Classical.decEq _
    @Probability.eventProb {x : {e : section18ComposedEdge input geom tupleD //
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1 = a_out} //
          section18ComposedLeafSample input geom tupleD a_out x = ℓ}
        (Subtype.fintype _)
        (fun x => Q (section18TreePathPositionAt input geom tupleD x.1.1))
      ≤ Probability.eventProb Q := by
  classical
  let := geom.fintypeL
  let : ∀ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
      Fintype (section18InnerInstance input geom tupleD e_out).Edge :=
    fun e_out => (section18InnerInstance input geom tupleD e_out).fintypeEdge
  let : Fintype (section18ComposedEdge input geom tupleD) :=
    (section18ComposedGraph input geom tupleD).fintypeEdge
  -- Reassociate the leaf-fiber as the `Σ` over leaf-pinned outer edges of inner edges.
  let J := {e_out : {e : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge //
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e = a_out} //
      input.outerTree.omegaToLeaf (geom.outerTuple input tupleD) a_out
        (geom.readerOmega (geom.outerTuple input tupleD)
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out.1))
        = ℓ}
  let E : {x : {e : section18ComposedEdge input geom tupleD //
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1 = a_out} //
        section18ComposedLeafSample input geom tupleD a_out x = ℓ}
      ≃ Σ eo : J, (section18InnerInstance input geom tupleD eo.1.1).Edge :=
    { toFun := fun x => ⟨⟨⟨x.1.1.1, x.1.2⟩, x.2⟩, x.1.1.2⟩
      invFun := fun s => ⟨⟨⟨s.1.1.1, s.2⟩, s.1.1.2⟩, s.1.2⟩
      left_inv := fun x => rfl
      right_inv := fun s => rfl }
  refine le_of_eq_of_le (Probability.eventProb_equiv E
    (fun x => Q (section18TreePathPositionAt input geom tupleD x.1.1))
    (fun s : Σ eo : J, (section18InnerInstance input geom tupleD eo.1.1).Edge =>
      Q (section18TreePathPositionAt input geom tupleD ⟨s.1.1.1, s.2⟩))
    (fun x => by rfl)) ?_
  refine section18_eventProb_sigma_le_of_fiber
    (Bad := fun s : Σ eo : J, (section18InnerInstance input geom tupleD eo.1.1).Edge =>
      Q (section18TreePathPositionAt input geom tupleD ⟨s.1.1.1, s.2⟩))
    (eventProb_nonneg Q) (fun eo => ?_)
  exact section18_innerPositionMarginal input geom tupleD eo.1.1 Q

/-- **The §18.4(b) joint (position, leaf) marginal.**  Over the composed `left = a_out`
fiber, the conditional `eventProb` of a joint predicate `Q` on the sampled
`(position, leaf)` is at most the uniform product `eventProb` of `Q` over
`Position × (a_out's tree leaves)`.  Splits the leaf coordinate
(`section18_composedLeafFiber_card` constant fibers + `section18_eventProb_le_avg_fiber`),
bounds each leaf-fiber by the position marginal
(`section18_composedLeafFiber_positionMarginal`), and recombines the leaf-average into
the product `eventProb` (`section18_avg_eq_avg_fiber` on `Prod.snd`). -/
theorem section18_jointPositionLeafMarginal (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
    (Q : (Fin input.inner.source.extensionDegree → geom.L) →
        (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf → Prop)
    [∀ p, DecidablePred (Q p)] :
    letI := geom.fintypeL
    letI : Fintype (section18ComposedEdge input geom tupleD) :=
      (section18ComposedGraph input geom tupleD).fintypeEdge
    @Probability.eventProb {e : section18ComposedEdge input geom tupleD //
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1 = a_out}
        (Subtype.fintype _)
        (fun x => Q (section18TreePathPositionAt input geom tupleD x.1)
          (section18ComposedLeafSample input geom tupleD a_out x))
      ≤ @Probability.eventProb
          ((Fin input.inner.source.extensionDegree → geom.L) ×
            (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf)
          inferInstance (fun s => Q s.1 s.2) := by
  classical
  let := geom.fintypeL
  let : Fintype (section18ComposedEdge input geom tupleD) :=
    (section18ComposedGraph input geom tupleD).fintypeEdge
  let : DecidableEq (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf :=
    Classical.decEq _
  -- (1) Split off the leaf coordinate using the constant leaf fibers.
  refine le_trans
    (section18_eventProb_le_avg_fiber
      (sample := section18ComposedLeafSample input geom tupleD a_out)
      (N := input.outerTree.outLabelMultiplicity *
        (Fintype.card input.inner.uniformStructure.A * input.inner.params.degLeft))
      (section18_composedLeafFiber_card input geom tupleD a_out)
      (E := fun x => Q (section18TreePathPositionAt input geom tupleD x.1)
        (section18ComposedLeafSample input geom tupleD a_out x))
      (g := fun ℓ => Probability.eventProb (fun p => Q p ℓ))
      (fun ℓ => ?_)) ?_
  · -- (2) within leaf-fiber: the event is `Q (position) ℓ`, bounded by the position marginal.
    refine le_trans (le_of_eq ?_)
      (section18_composedLeafFiber_positionMarginal input geom tupleD a_out ℓ
        (fun p => Q p ℓ))
    refine Probability.eventProb_equiv (Equiv.refl _) _ _ (fun ω => ?_)
    simp only [Equiv.refl_apply]
    rw [ω.2]
  · -- (3) the leaf-average of the per-leaf position eventProb is the product eventProb.
    refine le_of_eq ?_
    -- product eventProb = avg over leaves of the per-leaf-fiber eventProb (`Prod.snd` fibers).
    have hfibcard : ∀ ℓ : (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf,
        Fintype.card {s : (Fin input.inner.source.extensionDegree → geom.L) ×
            (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf // s.2 = ℓ}
          = Fintype.card (Fin input.inner.source.extensionDegree → geom.L) :=
      fun ℓ => Fintype.card_congr
        { toFun := fun s => s.1.1
          invFun := fun p => ⟨(p, ℓ), rfl⟩
          left_inv := by rintro ⟨⟨p, ℓ'⟩, (rfl : ℓ' = ℓ)⟩; rfl
          right_inv := fun p => rfl }
    rw [section18_eventProb_eq_avg_fiber
      (Ω := (Fin input.inner.source.extensionDegree → geom.L) ×
        (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf)
      (Point := (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf)
      (fun s => s.2) (Fintype.card (Fin input.inner.source.extensionDegree → geom.L)) hfibcard
      (fun s => Q s.1 s.2)]
    refine congrArg (fun f => Probability.avg f) ?_
    funext ℓ
    exact (Probability.eventProb_equiv
        (Ω := Fin input.inner.source.extensionDegree → geom.L)
        (Ω' := {s : (Fin input.inner.source.extensionDegree → geom.L) ×
          (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Leaf // s.2 = ℓ})
        { toFun := fun p => ⟨(p, ℓ), rfl⟩
          invFun := fun s => s.1.1
          left_inv := fun p => rfl
          right_inv := by rintro ⟨⟨p, ℓ'⟩, (rfl : ℓ' = ℓ)⟩; rfl }
        (fun p => Q p ℓ)
        (fun s => Q s.1.1 s.1.2)
        (fun p => by rfl))

/--
At a composed edge, the path block of the inner queried tuple is exactly the ancestor
point of the sampled outer Tree-Path leaf paired with the sampled Hadamard position.
This is the coordinate identity needed to turn composed `sat` into the Section 17
Tree-Path acceptance predicate.
-/
theorem section18FiberTuple_pathSlot_eq_treePathSample
    (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (e : section18ComposedEdge input geom tupleD)
    (h : Fin input.outer.params.depth) :
    section18FiberTuple input geom tupleD e.1
        (input.inner.uniformStructure.tupleIndex
          ((section18InnerInstance input geom tupleD e.1).left e.2))
        (section18PathSlot input h) =
      geom.innerPointEquiv.symm
        (input.outerTree.pointSpec (geom.outerTuple input tupleD)
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)
          (section18TreePathLeafAt input geom tupleD e.1) h,
          section18TreePathPositionAt input geom tupleD e) := by
  simp only [section18FiberTuple, section18QueriedPoints, section18PathSlot,
    section18TreePathLeafAt, section18TreePathPositionAt, section18RandomPointAt,
    Equiv.apply_symm_apply]

/--
At a composed edge, the random block of the inner queried tuple is the same random
queried point whose `L^τ` coordinate supplies the Tree-Path position.  This is the
BAD₂/random-point side of the same sampled-edge geometry.
-/
theorem section18FiberTuple_randomSlot_eq_randomPointAt
    (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (e : section18ComposedEdge input geom tupleD) :
    section18FiberTuple input geom tupleD e.1
        (input.inner.uniformStructure.tupleIndex
          ((section18InnerInstance input geom tupleD e.1).left e.2))
        (section18RandomSlot input) =
      section18RandomPointAt input geom tupleD e.1 e.2 := by
  simp only [section18FiberTuple, section18QueriedPoints, section18RandomSlot,
    section18RandomPointAt, Equiv.apply_symm_apply]

/--
A satisfied composed edge supplies the node table seen by the sampled Tree-Path leaf.

This is the first step of the Proposition 18.4(b) argument: from composed
edge-satisfaction we obtain the node assignment witnessing the outer tree-SAT condition,
then restrict it to the reader leaf carried by the outer edge label.
-/
theorem section18_satisfiesEdgeUnder_sampledPathNodeValue
    (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A →
      (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    (e : section18ComposedEdge input geom tupleD)
    (hSat : (section18ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e) :
    ∃ nodeVal :
        (input.outerTree.treeShape (geom.outerTuple input tupleD)
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)).Node →
          input.inner.sourceDomain.Value,
      ∀ h : Fin input.outer.params.depth,
        (section18InnerInstance input geom tupleD e.1).eval
            ((section18InnerInstance input geom tupleD e.1).left e.2)
            (section18RestrictSigmaA input
              (CA ((section18ComposedGraph input geom tupleD).left e))
              (geom.readerOmega (geom.outerTuple input tupleD)
                ((input.outer.instanceOf
                  (geom.outerTuple input tupleD)).evalGraph.graph.label e.1)))
            (section18PathSlot input h) =
          nodeVal
            ((input.outerTree.treeShape (geom.outerTuple input tupleD)
              ((input.outer.instanceOf
                (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)).nodeAt
              (section18TreePathLeafAt input geom tupleD e.1)
              ⟨h.1, by
                rw [input.outerTree.treeShape_depth_eq]
                exact Nat.lt_succ_of_lt h.2⟩) := by
  rcases hSat with ⟨hTreeSat, _hProj⟩
  rcases hTreeSat with ⟨nodeVal, hnode⟩
  refine ⟨nodeVal, fun h => ?_⟩
  simpa [section18ComposedGraph, section18InnerInstance, section18InnerInstanceAt,
    section18TreePathLeafAt] using
    hnode
      (geom.readerOmega (geom.outerTuple input tupleD)
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e.1))
      h

/-- **Reads implies agree** (the main step of the BAD₂ pairwise bound): if an inner edge `e_in`
reads both inner messages `f` and `g`, then `f` and `g` agree at the random queried point of
`e_in`, since both are read at the random slot. -/
theorem section18_readsBoth_agree_at_randomPoint
    (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (CAin : (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.graph.A →
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).SigmaA.Decoded)
    (CBin : (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.graph.B →
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).SigmaB.Decoded)
    (e_in : (section18InnerInstance input geom tupleD e_out).Edge)
    (f g : input.inner.sourceDomain.Decoded)
    (hf : (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.ReadsUnder
        CAin CBin e_in f)
    (hg : (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.ReadsUnder
        CAin CBin e_in g) :
    f.1 (section18RandomPointAt input geom tupleD e_out e_in)
      = g.1 (section18RandomPointAt input geom tupleD e_out e_in) := by
  unfold GenericComposableEvaluationGraph.ReadsUnder at hf hg
  have hfj := hf (section18RandomSlot input)
  have hgj := hg (section18RandomSlot input)
  simp only [section18FiberTuple, section18QueriedPoints, section18RandomSlot,
    Equiv.apply_symm_apply] at hfj hgj
  exact hfj.symm.trans hgj

/-- **BAD₂ pairwise collision.**  If distinct inner messages agree on at most a `ρ` fraction of
inner source points, then the probability that a uniform inner edge of the fiber over `e_out`
reads two distinct messages `f ≠ g` is at most `ρ` (via `section18_randomPointMarginal`). -/
theorem section18_bad2_pair_collision_le
    (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (CAin : (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.graph.A →
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).SigmaA.Decoded)
    (CBin : (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.graph.B →
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).SigmaB.Decoded)
    (ρ : ℝ)
    (hdist : ∀ f g : input.inner.sourceDomain.Decoded, f ≠ g →
      Probability.eventProb (fun p : input.inner.sourceDomain.Point => f.1 p = g.1 p) ≤ ρ)
    (f g : input.inner.sourceDomain.Decoded) (hfg : f ≠ g) :
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      (fun e_in =>
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.ReadsUnder
            CAin CBin e_in f ∧
          (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.ReadsUnder
            CAin CBin e_in g)
      ≤ ρ := by
  classical
  let : Fintype (section18InnerInstance input geom tupleD e_out).Edge :=
    (section18InnerInstance input geom tupleD e_out).fintypeEdge
  refine le_trans (Probability.eventProb_mono (fun e_in h =>
      section18_readsBoth_agree_at_randomPoint input geom tupleD e_out CAin CBin e_in f g h.1 h.2))
    (le_trans
      (section18_randomPointMarginal input geom tupleD e_out (fun p => f.1 p = g.1 p))
      (hdist f g hfg))

/-- **The canonical inner list-decode `f_{b_out,·}`** at confidence `δin`; here it is the
projection list `section18ProjList` at `δin` (compare `section18InnerMsgs'`, the inner
list-decoder output). -/
noncomputable def section18InnerMsgs (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    {δin : ℝ} (hδin : (section18ComposedQuality input).deltaMin ≤ δin) (hδin1 : δin < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    List input.inner.sourceDomain.Decoded :=
  section18ProjList input geom tupleD CA hδin hδin1 e_out

/-- **The BAD₂ event** at a composed edge `e = ⟨e_out, e_in⟩`: the inner edge is satisfied under
the induced inner assignments and reads some projection-list candidate `f` (at `δ`) that is not
in the inner list `section18InnerMsgs` (at `δin`). -/
def section18BAD2 (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    {δin : ℝ} (hδin : (section18ComposedQuality input).deltaMin ≤ δin) (hδin1 : δin < 1)
    (e : section18ComposedEdge input geom tupleD) : Prop :=
  (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
      (section18InducedInnerCA input geom tupleD e.1 CA)
      (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
    ∃ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 ∧
      f ∉ section18InnerMsgs input geom tupleD CA hδin hδin1 e.1 ∧
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f

section
variable (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)

/-- The "reads f" event for fixed candidate `f`. -/
def hEB_reads
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (f : input.inner.sourceDomain.Decoded)
    (e_in : (section18InnerInstance input geom tupleD e_out).Edge) : Prop :=
  (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.ReadsUnder
    (section18InducedInnerCA input geom tupleD e_out CA)
    (section18InducedInnerCB input geom tupleD e_out CB) e_in f

/-- Collision side: `eventProb(reads f ∧ ∃ g ∈ innerMsgs, reads g) ≤
    (innerMsgs.length) · innerCodeRelativeDistance`, when `f ∉ innerMsgs`. -/
theorem hEB_collision_le
    {δin : ℝ} (hδin : (section18ComposedQuality input).deltaMin ≤ δin) (hδin1 : δin < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (f : input.inner.sourceDomain.Decoded)
    (hf : f ∉ section18InnerMsgs input geom tupleD CA hδin hδin1 e_out) :
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      (fun e_in => hEB_reads input geom tupleD CA CB e_out f e_in ∧
        ∃ g, g ∈ section18InnerMsgs input geom tupleD CA hδin hδin1 e_out ∧
          hEB_reads input geom tupleD CA CB e_out g e_in)
      ≤ ((section18InnerMsgs input geom tupleD CA hδin hδin1 e_out).length : ℝ)
        * geom.innerCodeRelativeDistance := by
  classical
  let := (section18InnerInstance input geom tupleD e_out).fintypeEdge
  set L := section18InnerMsgs input geom tupleD CA hδin hδin1 e_out with hL
  -- Rewrite the inner existential as one ranging over the Fintype `{g // g ∈ L.toFinset}`.
  have hrw : (fun e_in : (section18InnerInstance input geom tupleD e_out).Edge =>
        hEB_reads input geom tupleD CA CB e_out f e_in ∧
        ∃ g, g ∈ L ∧ hEB_reads input geom tupleD CA CB e_out g e_in)
      = (fun e_in : (section18InnerInstance input geom tupleD e_out).Edge =>
          ∃ g : {g // g ∈ L.toFinset},
          hEB_reads input geom tupleD CA CB e_out f e_in ∧
          hEB_reads input geom tupleD CA CB e_out g.1 e_in) := by
    funext e_in
    apply propext
    constructor
    · rintro ⟨hr, g, hg, hrg⟩
      exact ⟨⟨g, by rw [List.mem_toFinset]; exact hg⟩, hr, hrg⟩
    · rintro ⟨⟨g, hg⟩, hr, hrg⟩
      exact ⟨hr, g, by rw [List.mem_toFinset] at hg; exact hg, hrg⟩
  rw [hrw]
  -- Union bound over the candidate subtype.
  refine le_trans (Probability.eventProb_exists_le_sum
    (ι := {g // g ∈ L.toFinset})
    (E := fun g e_in => hEB_reads input geom tupleD CA CB e_out f e_in ∧
      hEB_reads input geom tupleD CA CB e_out g.1 e_in)) ?_
  -- Each summand `≤ ρ` (collision pairwise bound), `f ≠ g` since `f ∉ L ∋ g`.
  have hsummand : ∀ g : {g // g ∈ L.toFinset},
      @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge _
        (fun e_in => hEB_reads input geom tupleD CA CB e_out f e_in ∧
        hEB_reads input geom tupleD CA CB e_out g.1 e_in)
        ≤ geom.innerCodeRelativeDistance := by
    rintro ⟨g, hg⟩
    have hfg : f ≠ g := by
      intro h
      apply hf
      rw [hL, h]
      rw [List.mem_toFinset] at hg
      exact hg
    exact section18_bad2_pair_collision_le input geom tupleD e_out
      (section18InducedInnerCA input geom tupleD e_out CA)
      (section18InducedInnerCB input geom tupleD e_out CB)
      geom.innerCodeRelativeDistance geom.inner_code_relative_distance f g hfg
  refine le_trans (Finset.sum_le_card_nsmul Finset.univ _ geom.innerCodeRelativeDistance
    (fun g _ => hsummand g)) ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ geom.innerCodeRelativeDistance_nonneg
  rw [Finset.card_univ]
  have hcard : Fintype.card {g // g ∈ L.toFinset} = L.toFinset.card :=
    Fintype.card_coe _
  rw [hcard]
  exact_mod_cast List.toFinset_card_le L

/-- The "satisfied" event for the fiber over `e_out`. -/
def hEB_sat
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (e_in : (section18InnerInstance input geom tupleD e_out).Edge) : Prop :=
  (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.SatisfiesEdgeUnder
    (section18InducedInnerCA input geom tupleD e_out CA)
    (section18InducedInnerCB input geom tupleD e_out CB) e_in

/-- Remainder side: `eventProb(sat ∧ ∀ g ∈ innerMsgs, ¬reads g) ≤ (innerSC+1)·δin`.
    This is `section18ProjList_spec.2` at `δin` (innerMsgs ≡ projList @ δin defeq). -/
theorem hEB_remainder_le
    {δin : ℝ} (hδin : (section18ComposedQuality input).deltaMin ≤ δin) (hδin1 : δin < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      (fun e_in => hEB_sat input geom tupleD CA CB e_out e_in ∧
        ∀ g, g ∈ section18InnerMsgs input geom tupleD CA hδin hδin1 e_out →
          ¬ hEB_reads input geom tupleD CA CB e_out g e_in)
      ≤ (geom.innerSoundnessConstant + 1) * δin :=
  (section18ProjList_spec input geom tupleD CA CB hδin hδin1 e_out).2

/-- The per-candidate `Q f` bound:
    `eventProb(Q f) ≤ (innerMsgs.length)·ρ + (innerSC+1)·δin`. -/
theorem hEB_Q_le
    {δin : ℝ} (hδin : (section18ComposedQuality input).deltaMin ≤ δin) (hδin1 : δin < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (f : input.inner.sourceDomain.Decoded)
    (hf : f ∉ section18InnerMsgs input geom tupleD CA hδin hδin1 e_out) :
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      (fun e_in =>
        hEB_sat input geom tupleD CA CB e_out e_in ∧
        f ∉ section18InnerMsgs input geom tupleD CA hδin hδin1 e_out ∧
        hEB_reads input geom tupleD CA CB e_out f e_in)
      ≤ ((section18InnerMsgs input geom tupleD CA hδin hδin1 e_out).length : ℝ)
          * geom.innerCodeRelativeDistance
        + (geom.innerSoundnessConstant + 1) * δin := by
  classical
  let := (section18InnerInstance input geom tupleD e_out).fintypeEdge
  set L := section18InnerMsgs input geom tupleD CA hδin hδin1 e_out with hL
  -- Cover `Q f` by collision-side `A` and remainder-side `B`.
  refine le_trans
    (Probability.eventProb_union3_le
      (Bad := fun e_in =>
        hEB_sat input geom tupleD CA CB e_out e_in ∧
        f ∉ L ∧ hEB_reads input geom tupleD CA CB e_out f e_in)
      (A := fun e_in => hEB_reads input geom tupleD CA CB e_out f e_in ∧
        ∃ g, g ∈ L ∧ hEB_reads input geom tupleD CA CB e_out g e_in)
      (B := fun e_in => hEB_sat input geom tupleD CA CB e_out e_in ∧
        ∀ g, g ∈ L → ¬ hEB_reads input geom tupleD CA CB e_out g e_in)
      (C := fun _ => False)
      (fun e_in hbad => ?cover)) ?bound
  case cover =>
    obtain ⟨hsat, _hfnotin, hrf⟩ := hbad
    by_cases hex : ∃ g, g ∈ L ∧ hEB_reads input geom tupleD CA CB e_out g e_in
    · exact Or.inl ⟨hrf, hex⟩
    · refine Or.inr (Or.inl ⟨hsat, ?_⟩)
      intro g hg hrg
      exact hex ⟨g, hg, hrg⟩
  case bound =>
    have hA := hEB_collision_le input geom tupleD CA CB hδin hδin1 e_out f hf
    have hB := hEB_remainder_le input geom tupleD CA CB hδin hδin1 e_out
    rw [Probability.eventProb_false]
    rw [← hL] at hA hB
    linarith

/-- The per-candidate `Q f` bound, uniform in `f` (no `f ∉ innerMsgs` hypothesis):
    when `f ∈ innerMsgs` the event is empty, so the same bound holds. -/
theorem hEB_Q_le'
    {δin : ℝ} (hδin : (section18ComposedQuality input).deltaMin ≤ δin) (hδin1 : δin < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (f : input.inner.sourceDomain.Decoded) (hδin0 : 0 ≤ δin) :
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      (fun e_in =>
        hEB_sat input geom tupleD CA CB e_out e_in ∧
        f ∉ section18InnerMsgs input geom tupleD CA hδin hδin1 e_out ∧
        hEB_reads input geom tupleD CA CB e_out f e_in)
      ≤ ((section18InnerMsgs input geom tupleD CA hδin hδin1 e_out).length : ℝ)
          * geom.innerCodeRelativeDistance
        + (geom.innerSoundnessConstant + 1) * δin := by
  classical
  let := (section18InnerInstance input geom tupleD e_out).fintypeEdge
  by_cases hf : f ∉ section18InnerMsgs input geom tupleD CA hδin hδin1 e_out
  · exact hEB_Q_le input geom tupleD CA CB hδin hδin1 e_out f hf
  · -- `f ∈ innerMsgs`: the event is empty, so eventProb = 0 ≤ RHS (nonneg).
    rw [not_not] at hf
    have hempty : @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge _
        (fun e_in =>
          hEB_sat input geom tupleD CA CB e_out e_in ∧
          f ∉ section18InnerMsgs input geom tupleD CA hδin hδin1 e_out ∧
          hEB_reads input geom tupleD CA CB e_out f e_in)
        = 0 := by
      have : (fun e_in : (section18InnerInstance input geom tupleD e_out).Edge =>
          hEB_sat input geom tupleD CA CB e_out e_in ∧
          f ∉ section18InnerMsgs input geom tupleD CA hδin hδin1 e_out ∧
          hEB_reads input geom tupleD CA CB e_out f e_in) = (fun _ => False) := by
        funext e_in
        apply propext
        constructor
        · rintro ⟨_, hfn, _⟩; exact hfn hf
        · intro h; exact h.elim
      rw [this]; exact Probability.eventProb_false
    rw [hempty]
    have h1 : (0 : ℝ) ≤ ((section18InnerMsgs input geom tupleD CA hδin hδin1 e_out).length : ℝ)
        * geom.innerCodeRelativeDistance :=
      mul_nonneg (Nat.cast_nonneg _) geom.innerCodeRelativeDistance_nonneg
    have h2 : (0 : ℝ) ≤ (geom.innerSoundnessConstant + 1) * δin :=
      mul_nonneg (by have := geom.innerSoundnessConstant_nonneg; linarith) hδin0
    linarith

/-- **The per-fiber BAD₂ bound**: `eventProb(BAD₂ fiber) ≤ 2δ`.
The probabilistic argument: a union over the `≤ l'_in` candidates
`f ∈ section18ProjList`, per candidate a collision-side `≤ l_in·ρ` (`hEB_Q_le`, via the
pairwise relative-distance `section18_bad2_pair_collision_le`) plus an inner-list-decode
remainder `≤ (innerSoundnessConstant+1)·δin` (`section18ProjList_spec` at `δin`).  The two
inequalities `habs1`/`habs2` are the paper's §9 parameter-setting absorptions
(`l'_in·l_in·ρ ≤ δ` and `l'_in·(innerSC+1)·δin ≤ δ`); they are hypotheses because they
constrain `δin`/`δ_min` against the abstract list-length and distance data
(`section18ProjList_spec.1`, `innerCodeRelativeDistance_le`), and with `δin` a free
threshold the product is unbounded. -/
theorem section18_hEB
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    {δin : ℝ} (hδin : (section18ComposedQuality input).deltaMin ≤ δin) (hδin1 : δin < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (habs1 : ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
        (((section18InnerMsgs input geom tupleD CA hδin hδin1 e_out).length : ℝ)
          * geom.innerCodeRelativeDistance) ≤ δ)
    (habs2 : ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
        ((geom.innerSoundnessConstant + 1) * δin) ≤ δ) :
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      (fun e_in => section18BAD2 input geom tupleD CA CB hδ hδ1 hδin hδin1 ⟨e_out, e_in⟩)
      ≤ 2 * δ := by
  classical
  let := (section18InnerInstance input geom tupleD e_out).fintypeEdge
  have hδin0 : 0 ≤ δin :=
    le_of_lt (lt_of_lt_of_le (section18ComposedQuality input).deltaMin_pos hδin)
  set P := section18ProjList input geom tupleD CA hδ hδ1 e_out with hP
  -- Rewrite the BAD₂ fiber event as a candidate-indexed existential.
  have hrw : (fun e_in : (section18InnerInstance input geom tupleD e_out).Edge =>
        section18BAD2 input geom tupleD CA CB hδ hδ1 hδin hδin1 ⟨e_out, e_in⟩)
      = (fun e_in : (section18InnerInstance input geom tupleD e_out).Edge =>
          ∃ f : {f // f ∈ P.toFinset},
            hEB_sat input geom tupleD CA CB e_out e_in ∧
            f.1 ∉ section18InnerMsgs input geom tupleD CA hδin hδin1 e_out ∧
            hEB_reads input geom tupleD CA CB e_out f.1 e_in) := by
    funext e_in
    apply propext
    unfold section18BAD2 hEB_sat hEB_reads
    constructor
    · rintro ⟨hsat, f, hfP, hfnotin, hrf⟩
      refine ⟨⟨f, by rw [List.mem_toFinset]; exact hfP⟩, hsat, hfnotin, hrf⟩
    · rintro ⟨⟨f, hfP⟩, hsat, hfnotin, hrf⟩
      exact ⟨hsat, f, by rw [List.mem_toFinset] at hfP; exact hfP, hfnotin, hrf⟩
  rw [hrw]
  -- Union bound over the candidate subtype.
  refine le_trans (Probability.eventProb_exists_le_sum
    (ι := {f // f ∈ P.toFinset})
    (E := fun f e_in =>
      hEB_sat input geom tupleD CA CB e_out e_in ∧
      f.1 ∉ section18InnerMsgs input geom tupleD CA hδin hδin1 e_out ∧
      hEB_reads input geom tupleD CA CB e_out f.1 e_in)) ?_
  -- Per-candidate bound.
  have hsummand : ∀ f : {f // f ∈ P.toFinset},
      @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge _
        (fun e_in =>
          hEB_sat input geom tupleD CA CB e_out e_in ∧
          f.1 ∉ section18InnerMsgs input geom tupleD CA hδin hδin1 e_out ∧
          hEB_reads input geom tupleD CA CB e_out f.1 e_in)
        ≤ ((section18InnerMsgs input geom tupleD CA hδin hδin1 e_out).length : ℝ)
            * geom.innerCodeRelativeDistance
          + (geom.innerSoundnessConstant + 1) * δin :=
    fun f => hEB_Q_le' input geom tupleD CA CB hδin hδin1 e_out f.1 hδin0
  -- Sum over candidates ≤ card · per-candidate bound.
  refine le_trans (Finset.sum_le_card_nsmul Finset.univ _ _ (fun f _ => hsummand f)) ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
  -- The per-candidate bound is nonnegative, so we may replace `P.toFinset.card` by `P.length`.
  set X : ℝ := ((section18InnerMsgs input geom tupleD CA hδin hδin1 e_out).length : ℝ)
        * geom.innerCodeRelativeDistance
      + (geom.innerSoundnessConstant + 1) * δin with hX
  have hXnonneg : 0 ≤ X := by
    have h1 : (0 : ℝ) ≤ ((section18InnerMsgs input geom tupleD CA hδin hδin1 e_out).length : ℝ)
        * geom.innerCodeRelativeDistance :=
      mul_nonneg (Nat.cast_nonneg _) geom.innerCodeRelativeDistance_nonneg
    have h2 : (0 : ℝ) ≤ (geom.innerSoundnessConstant + 1) * δin :=
      mul_nonneg (by have := geom.innerSoundnessConstant_nonneg; linarith) hδin0
    rw [hX]; linarith
  have hcard : (P.toFinset.card : ℝ) ≤ (P.length : ℝ) := by
    exact_mod_cast List.toFinset_card_le P
  refine le_trans (mul_le_mul_of_nonneg_right hcard hXnonneg) ?_
  -- The §9 parameter-setting absorptions: distribute the product and
  -- bound each summand by `δ` (`habs1`/`habs2`), summing to `2δ`.
  rw [hX, mul_add]
  exact le_trans (add_le_add habs1 habs2) (le_of_eq (by ring))

end

/-- **The U-side bound** of the §18 soundness cover: if an event `EB` on composed edges has
probability at most `K·δ` on every inner fiber, then the composed probability of "the inner edge is
satisfied under the induced inner assignments but reads none of `section18ProjList`" or `EB` is
at most `((innerSoundnessConstant + 1) + K)·δ`.  Combines the projection-step bound
`section18ProjList_spec` with the fiber reduction `section18_soundness_fiberReduction`. -/
theorem section18_UBound (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (K : ℝ) (hK : 0 ≤ K)
    (EB : section18ComposedEdge input geom tupleD → Prop) [DecidablePred EB]
    (hEB : ∀ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
      @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
          (section18InnerInstance input geom tupleD e_out).fintypeEdge
        (fun e_in => EB ⟨e_out, e_in⟩) ≤ K * δ) :
    @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
        (section18ComposedGraph input geom tupleD).fintypeEdge
      (fun e =>
        ((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
          ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
            ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
                (section18InducedInnerCA input geom tupleD e.1 CA)
                (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f)
        ∨ EB e)
      ≤ ((geom.innerSoundnessConstant + 1) + K) * δ := by
  classical
  have hδ0 : 0 ≤ δ := le_of_lt (lt_of_lt_of_le (section18ComposedQuality input).deltaMin_pos hδ)
  refine section18_soundness_fiberReduction input geom tupleD _ ?hC (fun e_out => ?_)
  · have hin : (0 : ℝ) ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
    nlinarith [hδ0, hK]
  · have hEA := (section18ProjList_spec input geom tupleD CA CB hδ hδ1 e_out).2
    have hEBe := hEB e_out
    let := (section18InnerInstance input geom tupleD e_out).fintypeEdge
    calc @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge _
          (fun e_in =>
            ((section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.SatisfiesEdgeUnder
                (section18InducedInnerCA input geom tupleD e_out CA)
                (section18InducedInnerCB input geom tupleD e_out CB) e_in ∧
              ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e_out →
                ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e_out)).evalGraph.ReadsUnder
                    (section18InducedInnerCA input geom tupleD e_out CA)
                    (section18InducedInnerCB input geom tupleD e_out CB) e_in f)
            ∨ EB ⟨e_out, e_in⟩)
        ≤ _ + _ + @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge _ (fun _ => False) :=
          Probability.eventProb_union3_le (fun e_in h => h.imp id Or.inl)
      _ ≤ (geom.innerSoundnessConstant + 1) * δ + K * δ + 0 :=
          add_le_add (add_le_add hEA hEBe) (le_of_eq Probability.eventProb_false)
      _ = ((geom.innerSoundnessConstant + 1) + K) * δ := by ring


/-- The `i0`-th inner list-decode element `f_{b_out,i0}`: the `getD i0`
of the inner uniform list-decoder of the induced right assignment `C_{B_in,b_out}`. -/
def section18InnerMsgAt (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ}
    (b_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.B) (i0 : ℕ) :
    input.inner.sourceDomain.Decoded :=
  (input.inner.uniformMaps.listDecoder (fun b_in => CB (b_out, b_in)) δ).getD i0 dflt

/-- The `i0`-th outer-target right assignment `C_{B_out,i0}`: `b_out ↦
innerMsgToOuterTarget (f_{b_out,i0})`.  This is the exact `CBout` used by
`section18ComposedMessages`'s `i0`-block. -/
def section18CBoutAt (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (i0 : ℕ) :
    (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.B →
      input.outer.targetDomain.Decoded :=
  fun b_out => geom.innerMsgToOuterTarget (section18InnerMsgAt input geom tupleD dflt CB (δ := δ) b_out i0)

/-- **Composed-message decomposition**: every element of `section18ComposedMessages` is
`messageTransport fout` for some outer message `fout` in the `i0`-th outer list-decode. -/
theorem section18ComposedMessages_mem_decomp (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤ δ)
    (hδ1 : δ < 1)
    (f : geom.composedDomain.Decoded)
    (hf : f ∈ section18ComposedMessages input geom tupleD dflt CB δ hδout hδ1) :
    ∃ i0 ∈ List.range (section18InnerListLen input δ),
      ∃ fout ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                  (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) hδout hδ1).choose,
        f = geom.messageTransport fout := by
  classical
  unfold section18ComposedMessages at hf
  rw [List.mem_flatMap] at hf
  obtain ⟨i0, hi0, hf2⟩ := hf
  rw [List.mem_map] at hf2
  obtain ⟨fout, hfout, rfl⟩ := hf2
  exact ⟨i0, hi0, fout, hfout, rfl⟩

/-- **Per-`i0` outer-closure bound** over the outer message list `outerSoundnessStep.choose`
(the one `section18ComposedMessages` transports): the composed `eventProb` of "e_out
satisfied under `(CAout, C_{B_out,i0})` but reads none of that list" is `≤ outerSC·δ`, via
the `Sigma.fst` marginal + the outer list-decoding bound. -/
theorem section18_perI0OuterClosure_le (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ1 : δ < 1)
    (hδout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤ δ)
    (i0 : ℕ)
    (CAout : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded) :
    @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
        (section18ComposedGraph input geom tupleD).fintypeEdge
      (fun e =>
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            CAout (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) e.1 ∧
          ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                      (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) hδout hδ1).choose →
            ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                CAout (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) e.1 f)
      ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * δ := by
  classical
  exact le_trans
    (section18_outerEventMarginal input geom tupleD
      (fun e_out =>
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            CAout (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) e_out ∧
          ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                      (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) hδout hδ1).choose →
            ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                CAout (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) e_out f))
    ((section18_outerSoundnessStep input (geom.outerTuple input tupleD)
        (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) hδout hδ1).choose_spec.2 CAout)

/-- **Two-threshold per-`i0` outer-closure bound** (the decoupled form used by
`section18_VBound`): the right target assignment `C_{B_out,i0}` uses the *inner*
threshold `δ` (the inner list element `f_{b_out,i0}` is at `δ`), while the outer
list-decoding step runs at the *separate, smaller* outer threshold `θ = δ_out`.  Gives the per-`i0`
bound `≤ outerSoundnessConstant · θ`; the union over the `l_in` indices then reabsorbs via
`section18OuterThreshold_absorption`. Proof identical to `section18_perI0OuterClosure_le` with `θ`
in the outer-step slots and `δ` kept in `section18CBoutAt`. -/
theorem section18_perI0OuterClosure_le' (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ θ : ℝ} (hθ1 : θ < 1)
    (hθout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤ θ)
    (i0 : ℕ)
    (CAout : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded) :
    @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
        (section18ComposedGraph input geom tupleD).fintypeEdge
      (fun e =>
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            CAout (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) e.1 ∧
          ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                      (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) hθout hθ1).choose →
            ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                CAout (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) e.1 f)
      ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * θ := by
  classical
  exact le_trans
    (section18_outerEventMarginal input geom tupleD
      (fun e_out =>
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            CAout (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) e_out ∧
          ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                      (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) hθout hθ1).choose →
            ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                CAout (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) e_out f))
    ((section18_outerSoundnessStep input (geom.outerTuple input tupleD)
        (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) hθout hθ1).choose_spec.2 CAout)

/-- **The V-side (outer-closure) bound** (the `l_in`-union slice
of Proposition 18.2): the composed `eventProb` that *some* `i0 ∈ [l_in]` has `e_out`
satisfied under `(CAoutOf i0, C_{B_out,i0})` yet reading none of the outer list-decode
(taken at the smaller threshold `δ_out = section18OuterThreshold input δ`) is
`≤ outerSoundnessConstant · δ`.  Union bound over `range (section18InnerListLen)`
(`eventProb_exists_le_sum`), each term `≤ outerSoundnessConstant · δ_out` by
`section18_perI0OuterClosure_le'`, reabsorbed by `section18OuterThreshold_absorption`
(`l_in · δ_out ≤ δ`), so no `l_in` factor remains. -/
theorem section18_VBound (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ0 : 0 < δ) (hθ1 : section18OuterThreshold input δ < 1)
    (hθout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin
        ≤ section18OuterThreshold input δ)
    (CAoutOf : ℕ → ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded)) :
    @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
        (section18ComposedGraph input geom tupleD).fintypeEdge
      (fun e => ∃ i0 ∈ List.range (section18InnerListLen input (section18InnerThreshold' input δ)),
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1 ∧
          ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                      (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) hθout hθ1).choose →
            ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1 f)
      ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * δ := by
  classical
  let := (section18ComposedGraph input geom tupleD).fintypeEdge
  have hSC0 : (0 : ℝ) ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant :=
    le_of_lt (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant_pos
  have habs : (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) * section18OuterThreshold input δ ≤ δ :=
    section18OuterThreshold_absorption input hδ0
  -- reindex the bounded existential `∃ i0 ∈ range L` to the Fintype `Fin L`.
  have hpred :
      (fun e : (section18ComposedGraph input geom tupleD).Edge =>
        ∃ i0 ∈ List.range (section18InnerListLen input (section18InnerThreshold' input δ)),
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) hθout hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1 f)
        = (fun e : (section18ComposedGraph input geom tupleD).Edge =>
            ∃ i0 : Fin (section18InnerListLen input (section18InnerThreshold' input δ)),
              (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
                  (CAoutOf i0.val) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0.val) e.1 ∧
                ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                            (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0.val) hθout hθ1).choose →
                  ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                      (CAoutOf i0.val) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0.val) e.1 f) := by
    funext e; apply propext; constructor
    · rintro ⟨i0, hi0, hPi⟩; exact ⟨⟨i0, List.mem_range.mp hi0⟩, hPi⟩
    · rintro ⟨⟨i0, hi0⟩, hPi⟩; exact ⟨i0, List.mem_range.mpr hi0, hPi⟩
  rw [hpred]
  refine le_trans (Probability.eventProb_exists_le_sum
    (ι := Fin (section18InnerListLen input (section18InnerThreshold' input δ)))
    (E := fun i0 (e : (section18ComposedGraph input geom tupleD).Edge) =>
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
          (CAoutOf i0.val) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0.val) e.1 ∧
        ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                    (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0.val) hθout hθ1).choose →
          ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
              (CAoutOf i0.val) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0.val) e.1 f)) ?_
  refine le_trans (Finset.sum_le_card_nsmul Finset.univ _
    ((input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
      * section18OuterThreshold input δ)
    (fun i0 _ => section18_perI0OuterClosure_le' input geom tupleD dflt CB hθ1 hθout i0.val
      (CAoutOf i0.val))) ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  calc (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) *
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
            * section18OuterThreshold input δ)
      = (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
          * ((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) * section18OuterThreshold input δ) := by ring
    _ ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * δ :=
        mul_le_mul_of_nonneg_left habs hSC0

/--
**Two-index V-side outer-closure bound** (paper Proposition 18.2).
`section18_VBound` unions only over the inner right-list index `i0`; the
paper also unions over the target outer assignment index `j0 ∈ [l_in^*]`.

This theorem performs that two-dimensional union and reabsorbs it with
`section18OuterThresholdWithTargets_absorption`.
-/
theorem section18_VBound_twoIndex
    (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hθ1 : section18OuterThresholdWithTargets input δ < 1)
    (hθout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin
        ≤ section18OuterThresholdWithTargets input δ)
    (CAoutOf : ℕ → ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded)) :
    @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
        (section18ComposedGraph input geom tupleD).fintypeEdge
      (fun e =>
        ∃ i0 ∈ List.range (section18InnerListLen input (section18InnerThreshold' input δ)),
          ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
            (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
                (CAoutOf j0)
                (section18CBoutAt input geom tupleD dflt CB
                  (δ := section18InnerThreshold' input δ) i0) e.1 ∧
              ∀ f, f ∈ (section18_outerSoundnessStep input
                          (geom.outerTuple input tupleD)
                          (section18CBoutAt input geom tupleD dflt CB
                            (δ := section18InnerThreshold' input δ) i0)
                          hθout hθ1).choose →
                ¬ (input.outer.instanceOf
                    (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                    (CAoutOf j0)
                    (section18CBoutAt input geom tupleD dflt CB
                      (δ := section18InnerThreshold' input δ) i0) e.1 f)
      ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * δ := by
  classical
  let := (section18ComposedGraph input geom tupleD).fintypeEdge
  set L : ℕ := section18InnerListLen input (section18InnerThreshold' input δ) with hL
  set J : ℕ := section18TargetOuterListLen input δ with hJ
  set θ : ℝ := section18OuterThresholdWithTargets input δ with hθ
  have hSC0 : (0 : ℝ) ≤
      (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant :=
    le_of_lt (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant_pos
  have habs : ((L : ℝ) * (J : ℝ)) * θ ≤ δ := by
    rw [hL, hJ, hθ]
    exact section18OuterThresholdWithTargets_absorption input hδ0
  have hpred :
      (fun e : (section18ComposedGraph input geom tupleD).Edge =>
        ∃ i0 ∈ List.range L, ∃ j0 ∈ List.range J,
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf j0)
              (section18CBoutAt input geom tupleD dflt CB
                (δ := section18InnerThreshold' input δ) i0) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input
                        (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB
                          (δ := section18InnerThreshold' input δ) i0)
                        hθout hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf j0)
                  (section18CBoutAt input geom tupleD dflt CB
                    (δ := section18InnerThreshold' input δ) i0) e.1 f)
        =
      (fun e : (section18ComposedGraph input geom tupleD).Edge =>
        ∃ ij : Fin L × Fin J,
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf ij.2.val)
              (section18CBoutAt input geom tupleD dflt CB
                (δ := section18InnerThreshold' input δ) ij.1.val) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input
                        (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB
                          (δ := section18InnerThreshold' input δ) ij.1.val)
                        hθout hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf ij.2.val)
                  (section18CBoutAt input geom tupleD dflt CB
                    (δ := section18InnerThreshold' input δ) ij.1.val) e.1 f) := by
    funext e
    apply propext
    constructor
    · rintro ⟨i0, hi0, j0, hj0, hP⟩
      exact ⟨(⟨i0, List.mem_range.mp hi0⟩, ⟨j0, List.mem_range.mp hj0⟩), hP⟩
    · rintro ⟨ij, hP⟩
      exact
        ⟨ij.1.val, List.mem_range.mpr ij.1.isLt,
          ij.2.val, List.mem_range.mpr ij.2.isLt, hP⟩
  change
    @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
        (section18ComposedGraph input geom tupleD).fintypeEdge
      (fun e =>
        ∃ i0 ∈ List.range L, ∃ j0 ∈ List.range J,
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf j0)
              (section18CBoutAt input geom tupleD dflt CB
                (δ := section18InnerThreshold' input δ) i0) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input
                        (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB
                          (δ := section18InnerThreshold' input δ) i0)
                        hθout hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf j0)
                  (section18CBoutAt input geom tupleD dflt CB
                    (δ := section18InnerThreshold' input δ) i0) e.1 f)
      ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * δ
  rw [hpred]
  refine le_trans (Probability.eventProb_exists_le_sum
    (ι := Fin L × Fin J)
    (E := fun ij (e : (section18ComposedGraph input geom tupleD).Edge) =>
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
          (CAoutOf ij.2.val)
          (section18CBoutAt input geom tupleD dflt CB
            (δ := section18InnerThreshold' input δ) ij.1.val) e.1 ∧
        ∀ f, f ∈ (section18_outerSoundnessStep input
                    (geom.outerTuple input tupleD)
                    (section18CBoutAt input geom tupleD dflt CB
                      (δ := section18InnerThreshold' input δ) ij.1.val)
                    hθout hθ1).choose →
          ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
              (CAoutOf ij.2.val)
              (section18CBoutAt input geom tupleD dflt CB
                (δ := section18InnerThreshold' input δ) ij.1.val) e.1 f)) ?_
  refine le_trans (Finset.sum_le_card_nsmul Finset.univ _
    ((input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * θ)
    (fun ij _ =>
      section18_perI0OuterClosure_le' input geom tupleD dflt CB
        (δ := section18InnerThreshold' input δ) (θ := θ)
        (by rw [hθ]; exact hθ1)
        (by rw [hθ]; exact hθout)
        ij.1.val (CAoutOf ij.2.val))) ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul]
  calc ((L : ℝ) * (J : ℝ)) *
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * θ)
      = (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant *
          (((L : ℝ) * (J : ℝ)) * θ) := by ring
    _ ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * δ :=
        mul_le_mul_of_nonneg_left habs hSC0

/-- **The canonical inner list-decode `f_{b_out,·}`**:
the inner uniform list-decoder of the induced right assignment `C_{B_in,b_out}`
(= `section18InducedInnerCB`, i.e. `b_in ↦ CB(right e_out, b_in)`) at confidence
`δin`.  This is the paper's `f_{b_out,1},…,f_{b_out,l_in}`, not the
projection list. -/
noncomputable def section18InnerMsgs' (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    (δin : ℝ)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    List input.inner.sourceDomain.Decoded :=
  input.inner.uniformMaps.listDecoder
    (section18InducedInnerCB input geom tupleD e_out CB) δin

/-- **The list `section18InnerMsgs'` matches `section18InnerMsgAt` via `getD`** (by defeq):
`section18InnerMsgAt … (right e_out) i0 = (section18InnerMsgs' … e_out).getD i0 dflt`. -/
theorem section18InnerMsgAt_eq_getD (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    (δin : ℝ)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (i0 : ℕ) :
    section18InnerMsgAt input geom tupleD dflt CB (δ := δin)
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e_out) i0
      = (section18InnerMsgs' input geom tupleD CB δin e_out).getD i0 dflt := by
  rfl

/-- **Composed `δ_min` dominates the inner algorithm's `δ_min`** (numeric domination):
`(section18ComposedQuality input).deltaMin ≥ y^c ≥ y = input.inner.quality.deltaMin`,
where `y = input.inner.quality.deltaMin ∈ (0,1)` and `c = lemma181ExplicitExponent ≤ 1/2`,
using `y^c ≥ y^1` for `c ≤ 1`.  Mirrors `section18_innerSqrtDeltaMin_le`. -/
theorem section18_innerDeltaMin_le (input : Section18CompositionInput)
    {δ : ℝ} (h : (section18ComposedQuality input).deltaMin ≤ δ) :
    input.inner.quality.deltaMin ≤ δ := by
  set y : ℝ := input.inner.quality.deltaMin with hy
  set c : ℝ := lemma181ExplicitExponent input.toLemma181Input with hc
  have hy0 : 0 < y := input.inner.quality.deltaMin_pos
  have hy1 : y ≤ 1 := le_of_lt input.inner.quality.deltaMin_lt_one
  have hc0 : 0 ≤ c := le_of_lt (lemma181ExplicitExponent_pos input.toLemma181Input)
  have hc1 : c ≤ 1 := by
    have hden2 : (2 : ℝ) ≤ lemma181ExplicitExponentDenominator input.toLemma181Input := by
      have hOuter : 0 ≤ input.toLemma181Input.outer_list_polynomial.exponent :=
        input.toLemma181Input.outer_list_polynomial.exponent_nonneg
      have hInner : 0 ≤ input.toLemma181Input.inner_list_polynomial.exponent :=
        input.toLemma181Input.inner_list_polynomial.exponent_nonneg
      have htail : 0 ≤
          ((2 ^ input.toLemma181Input.outer.params.depth : ℕ) : ℝ) *
            (16 + input.toLemma181Input.inner_list_polynomial.exponent) := by
        positivity
      have hquad : 0 ≤ 2 * input.toLemma181Input.inner_list_polynomial.exponent ^ 2 := by positivity
      have hlin4 : 0 ≤ 4 * input.toLemma181Input.inner_list_polynomial.exponent := by positivity
      unfold lemma181ExplicitExponentDenominator
      nlinarith
    rw [hc]
    unfold lemma181ExplicitExponent
    rw [div_le_iff₀ (lemma181ExplicitExponentDenominator_pos input.toLemma181Input)]
    nlinarith
  -- `y = y^1 ≤ y^c` since `0 < y ≤ 1` and `c ≤ 1`.
  have hstep : y ≤ y ^ c := by
    calc y = y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ y ^ c := Real.rpow_le_rpow_of_exponent_ge hy0 hy1 hc1
  have hstep4 : y ^ c ≤ lemma181CompositionDeltaMin input.toLemma181Input c := by
    unfold lemma181CompositionDeltaMin
    -- The inner term B5, at position 3 of `max B1 (max B4 (max B5 …))`.
    exact le_trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)
  calc y ≤ y ^ c := hstep
    _ ≤ lemma181CompositionDeltaMin input.toLemma181Input c := hstep4
    _ = (section18ComposedQuality input).deltaMin := rfl
    _ ≤ δ := h

/-- **(2) The membership bridge `Hmemberbridge`.**  Any `f0` in the inner list-decoder
list is `section18InnerMsgAt … (right e_out) i0` at its own index `i0`, and that index
is in `range (section18InnerListLen input δin)` because the list length is
`≤ listMax.bound δin ≤ ⌈listMax.bound δin⌉₊ = section18InnerListLen`.  Needs
`δin ≥ quality.deltaMin` and `δin < 1` to invoke the length bound. -/
theorem section18_Hmemberbridge' (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δin : ℝ} (hδin : input.inner.quality.deltaMin ≤ δin) (hδin1 : δin < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (f0 : input.inner.sourceDomain.Decoded)
    (hf0 : f0 ∈ section18InnerMsgs' input geom tupleD CB δin e_out) :
    ∃ i0 ∈ List.range (section18InnerListLen input δin),
      f0 = section18InnerMsgAt input geom tupleD dflt CB (δ := δin)
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e_out) i0 := by
  classical
  set L := section18InnerMsgs' input geom tupleD CB δin e_out with hL
  -- index of f0 in L
  set i0 := L.idxOf f0 with hi0
  have hlt : i0 < L.length := List.idxOf_lt_length_iff.mpr hf0
  refine ⟨i0, ?_, ?_⟩
  · -- i0 < L.length ≤ listMax.bound δin ≤ ⌈listMax.bound δin⌉₊ = section18InnerListLen
    rw [List.mem_range]
    have hlen : (L.length : ℝ) ≤ input.inner.quality.listMax.bound δin := by
      have := (input.inner.output_uniformListDecoding
        (section18FiberTuple input geom tupleD e_out)
        (section18InducedInnerCB input geom tupleD e_out CB)
        hδin hδin1).1
      simpa [hL, section18InnerMsgs'] using this
    have hle : i0 < L.length := hlt
    have : (i0 : ℝ) < input.inner.quality.listMax.bound δin :=
      lt_of_lt_of_le (by exact_mod_cast hle) hlen
    have hbnd : (i0 : ℝ) ≤ input.inner.quality.listMax.bound δin := le_of_lt this
    unfold section18InnerListLen
    exact Nat.lt_ceil.mpr this
  · -- f0 = L.getD i0 dflt = section18InnerMsgAt ... i0
    rw [section18InnerMsgAt_eq_getD]
    show f0 = L.getD i0 dflt
    rw [List.getD_eq_getElem?_getD, hi0, List.getElem?_idxOf hf0]
    rfl

/-- **Cover-shaped `Hmemberbridge`** at the composed `δ` (the `Hmemberbridge`
hypothesis of the cover, with `section18InnerMsgs'` in place of
`section18ProjList`): membership in the inner list-decoder list `f_{b_out,·}`
at `δ` yields `section18InnerMsgAt … (right e.1) i0`.  Uses
`section18_innerDeltaMin_le` to get `input.inner.quality.deltaMin ≤ δ` from the
composed `hδ`. -/
theorem section18_Hmemberbridge'_composed (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (e : section18ComposedEdge input geom tupleD)
    (f0 : input.inner.sourceDomain.Decoded)
    (hf0 : f0 ∈ section18InnerMsgs' input geom tupleD CB δ e.1) :
    ∃ i0 ∈ List.range (section18InnerListLen input δ),
      f0 = section18InnerMsgAt input geom tupleD dflt CB (δ := δ)
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) i0 :=
  section18_Hmemberbridge' input geom tupleD dflt CB
    (section18_innerDeltaMin_le input hδ) hδ1 e.1 f0 hf0


-- Collision, remainder and per-candidate bounds for the list `section18InnerMsgs'`.
section
variable (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)

/-- Collision side over the list `section18InnerMsgs'` (proof identical to
`hEB_collision_le`, `section18InnerMsgs'` in place of `section18InnerMsgs`; uses only pairwise
distance and list length, not the list identity). -/
theorem hEB_collision_le'
    (δin : ℝ)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (f : input.inner.sourceDomain.Decoded)
    (hf : f ∉ section18InnerMsgs' input geom tupleD CB δin e_out) :
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      (fun e_in => hEB_reads input geom tupleD CA CB e_out f e_in ∧
        ∃ g, g ∈ section18InnerMsgs' input geom tupleD CB δin e_out ∧
          hEB_reads input geom tupleD CA CB e_out g e_in)
      ≤ ((section18InnerMsgs' input geom tupleD CB δin e_out).length : ℝ)
        * geom.innerCodeRelativeDistance := by
  classical
  let := (section18InnerInstance input geom tupleD e_out).fintypeEdge
  set L := section18InnerMsgs' input geom tupleD CB δin e_out with hL
  have hrw : (fun e_in : (section18InnerInstance input geom tupleD e_out).Edge =>
        hEB_reads input geom tupleD CA CB e_out f e_in ∧
        ∃ g, g ∈ L ∧ hEB_reads input geom tupleD CA CB e_out g e_in)
      = (fun e_in : (section18InnerInstance input geom tupleD e_out).Edge =>
          ∃ g : {g // g ∈ L.toFinset},
          hEB_reads input geom tupleD CA CB e_out f e_in ∧
          hEB_reads input geom tupleD CA CB e_out g.1 e_in) := by
    funext e_in
    apply propext
    constructor
    · rintro ⟨hr, g, hg, hrg⟩
      exact ⟨⟨g, by rw [List.mem_toFinset]; exact hg⟩, hr, hrg⟩
    · rintro ⟨⟨g, hg⟩, hr, hrg⟩
      exact ⟨hr, g, by rw [List.mem_toFinset] at hg; exact hg, hrg⟩
  rw [hrw]
  refine le_trans (Probability.eventProb_exists_le_sum
    (ι := {g // g ∈ L.toFinset})
    (E := fun g e_in => hEB_reads input geom tupleD CA CB e_out f e_in ∧
      hEB_reads input geom tupleD CA CB e_out g.1 e_in)) ?_
  have hsummand : ∀ g : {g // g ∈ L.toFinset},
      @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge _
        (fun e_in => hEB_reads input geom tupleD CA CB e_out f e_in ∧
        hEB_reads input geom tupleD CA CB e_out g.1 e_in)
        ≤ geom.innerCodeRelativeDistance := by
    rintro ⟨g, hg⟩
    have hfg : f ≠ g := by
      intro h
      apply hf
      rw [hL, h]
      rw [List.mem_toFinset] at hg
      exact hg
    exact section18_bad2_pair_collision_le input geom tupleD e_out
      (section18InducedInnerCA input geom tupleD e_out CA)
      (section18InducedInnerCB input geom tupleD e_out CB)
      geom.innerCodeRelativeDistance geom.inner_code_relative_distance f g hfg
  refine le_trans (Finset.sum_le_card_nsmul Finset.univ _ geom.innerCodeRelativeDistance
    (fun g _ => hsummand g)) ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ geom.innerCodeRelativeDistance_nonneg
  rw [Finset.card_univ]
  have hcard : Fintype.card {g // g ∈ L.toFinset} = L.toFinset.card :=
    Fintype.card_coe _
  rw [hcard]
  exact_mod_cast List.toFinset_card_le L

/-- Remainder side via the inner list-decode soundness:
`≤ innerSoundnessConstant·δin` (not `(innerSC+1)·δin`). -/
theorem hEB_remainder_le'
    {δin : ℝ} (hδin : input.inner.quality.deltaMin ≤ δin) (hδin1 : δin < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      (fun e_in => hEB_sat input geom tupleD CA CB e_out e_in ∧
        ∀ g, g ∈ section18InnerMsgs' input geom tupleD CB δin e_out →
          ¬ hEB_reads input geom tupleD CA CB e_out g e_in)
      ≤ geom.innerSoundnessConstant * δin := by
  classical
  have hsound := (input.inner.output_uniformListDecoding
      (section18FiberTuple input geom tupleD e_out)
      (section18InducedInnerCB input geom tupleD e_out CB)
      hδin hδin1).2 (section18InducedInnerCA input geom tupleD e_out CA)
  have hscle :
      (input.inner.instanceOf (section18FiberTuple input geom tupleD e_out)).soundnessConstant
        ≤ geom.innerSoundnessConstant :=
    geom.inner_soundnessConstant_le (section18FiberTuple input geom tupleD e_out)
  have hδin0 : 0 ≤ δin := le_of_lt (lt_of_lt_of_le input.inner.quality.deltaMin_pos hδin)
  exact le_trans hsound (mul_le_mul_of_nonneg_right hscle hδin0)

/-- Per-candidate `Q f` bound with the list `section18InnerMsgs'`: `≤ (innerMsgs'.len)·ρ +
innerSC·δin`. -/
theorem hEB_Q_le'_new
    {δin : ℝ} (hδin : input.inner.quality.deltaMin ≤ δin) (hδin1 : δin < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (f : input.inner.sourceDomain.Decoded) :
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      (fun e_in =>
        hEB_sat input geom tupleD CA CB e_out e_in ∧
        f ∉ section18InnerMsgs' input geom tupleD CB δin e_out ∧
        hEB_reads input geom tupleD CA CB e_out f e_in)
      ≤ ((section18InnerMsgs' input geom tupleD CB δin e_out).length : ℝ)
          * geom.innerCodeRelativeDistance
        + geom.innerSoundnessConstant * δin := by
  classical
  let := (section18InnerInstance input geom tupleD e_out).fintypeEdge
  set L := section18InnerMsgs' input geom tupleD CB δin e_out with hL
  have hδin0 : 0 ≤ δin := le_of_lt (lt_of_lt_of_le input.inner.quality.deltaMin_pos hδin)
  by_cases hf : f ∉ L
  · -- collision ∪ remainder cover
    refine le_trans
      (Probability.eventProb_union3_le
        (Bad := fun e_in =>
          hEB_sat input geom tupleD CA CB e_out e_in ∧
          f ∉ L ∧ hEB_reads input geom tupleD CA CB e_out f e_in)
        (A := fun e_in => hEB_reads input geom tupleD CA CB e_out f e_in ∧
          ∃ g, g ∈ L ∧ hEB_reads input geom tupleD CA CB e_out g e_in)
        (B := fun e_in => hEB_sat input geom tupleD CA CB e_out e_in ∧
          ∀ g, g ∈ L → ¬ hEB_reads input geom tupleD CA CB e_out g e_in)
        (C := fun _ => False)
        (fun e_in hbad => ?cover)) ?bound
    case cover =>
      obtain ⟨hsat, _hfnotin, hrf⟩ := hbad
      by_cases hex : ∃ g, g ∈ L ∧ hEB_reads input geom tupleD CA CB e_out g e_in
      · exact Or.inl ⟨hrf, hex⟩
      · refine Or.inr (Or.inl ⟨hsat, ?_⟩)
        intro g hg hrg
        exact hex ⟨g, hg, hrg⟩
    case bound =>
      have hA := hEB_collision_le' input geom tupleD CA CB δin e_out f hf
      have hB := hEB_remainder_le' input geom tupleD CA CB hδin hδin1 e_out
      rw [Probability.eventProb_false]
      rw [← hL] at hA hB
      linarith
  · -- f ∈ L: event empty
    rw [not_not] at hf
    have hempty : @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge _
        (fun e_in =>
          hEB_sat input geom tupleD CA CB e_out e_in ∧
          f ∉ L ∧
          hEB_reads input geom tupleD CA CB e_out f e_in)
        = 0 := by
      have : (fun e_in : (section18InnerInstance input geom tupleD e_out).Edge =>
          hEB_sat input geom tupleD CA CB e_out e_in ∧
          f ∉ L ∧
          hEB_reads input geom tupleD CA CB e_out f e_in) = (fun _ => False) := by
        funext e_in
        apply propext
        constructor
        · rintro ⟨_, hfn, _⟩; exact hfn hf
        · intro h; exact h.elim
      rw [this]; exact Probability.eventProb_false
    rw [hempty]
    have h1 : (0 : ℝ) ≤ (L.length : ℝ) * geom.innerCodeRelativeDistance :=
      mul_nonneg (Nat.cast_nonneg _) geom.innerCodeRelativeDistance_nonneg
    have h2 : (0 : ℝ) ≤ geom.innerSoundnessConstant * δin :=
      mul_nonneg geom.innerSoundnessConstant_nonneg hδin0
    linarith


/-- **The BAD₂ event against `section18InnerMsgs'`**: as `section18BAD2`, but the excluded list is
the inner list-decoder output `section18InnerMsgs'` at confidence `δin`. -/
def section18BAD2' (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (δin : ℝ)
    (e : section18ComposedEdge input geom tupleD) : Prop :=
  (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
      (section18InducedInnerCA input geom tupleD e.1 CA)
      (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
    ∃ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 ∧
      f ∉ section18InnerMsgs' input geom tupleD CB δin e.1 ∧
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f

-- The lemmas `section18_hEB'` needs for the list `section18InnerMsgs'`.

section
variable (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)

/-- **The per-fiber BAD₂ bound against `section18InnerMsgs'`**: under the absorptions
`habs1` (`l'_in·l_in·ρ ≤ δ`) and `habs2` (`l'_in·innerSC·δin ≤ innerSC·δ`), the probability of the
event `section18BAD2'` on the inner fiber over `e_out` is at most `(1 + innerSoundnessConstant)·δ`.
The analogue of `section18_hEB` for the inner list-decoder output. -/
theorem section18_hEB'
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    {δin : ℝ} (hδin : input.inner.quality.deltaMin ≤ δin) (hδin1 : δin < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (habs1 : ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
        (((section18InnerMsgs' input geom tupleD CB δin e_out).length : ℝ)
          * geom.innerCodeRelativeDistance) ≤ δ)
    (habs2 : ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
        (geom.innerSoundnessConstant * δin) ≤ geom.innerSoundnessConstant * δ) :
    @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge
        (section18InnerInstance input geom tupleD e_out).fintypeEdge
      (fun e_in => section18BAD2' input geom tupleD CA CB hδ hδ1 δin ⟨e_out, e_in⟩)
      ≤ (1 + geom.innerSoundnessConstant) * δ := by
  classical
  let := (section18InnerInstance input geom tupleD e_out).fintypeEdge
  have hδin0 : 0 ≤ δin := le_of_lt (lt_of_lt_of_le input.inner.quality.deltaMin_pos hδin)
  set P := section18ProjList input geom tupleD CA hδ hδ1 e_out with hP
  -- Rewrite the BAD₂' fiber event as a candidate-indexed existential.
  have hrw : (fun e_in : (section18InnerInstance input geom tupleD e_out).Edge =>
        section18BAD2' input geom tupleD CA CB hδ hδ1 δin ⟨e_out, e_in⟩)
      = (fun e_in : (section18InnerInstance input geom tupleD e_out).Edge =>
          ∃ f : {f // f ∈ P.toFinset},
            hEB_sat input geom tupleD CA CB e_out e_in ∧
            f.1 ∉ section18InnerMsgs' input geom tupleD CB δin e_out ∧
            hEB_reads input geom tupleD CA CB e_out f.1 e_in) := by
    funext e_in
    apply propext
    unfold section18BAD2' hEB_sat hEB_reads
    constructor
    · rintro ⟨hsat, f, hfP, hfnotin, hrf⟩
      refine ⟨⟨f, by rw [List.mem_toFinset]; exact hfP⟩, hsat, hfnotin, hrf⟩
    · rintro ⟨⟨f, hfP⟩, hsat, hfnotin, hrf⟩
      exact ⟨hsat, f, by rw [List.mem_toFinset] at hfP; exact hfP, hfnotin, hrf⟩
  rw [hrw]
  -- Union bound over the candidate subtype.
  refine le_trans (Probability.eventProb_exists_le_sum
    (ι := {f // f ∈ P.toFinset})
    (E := fun f e_in =>
      hEB_sat input geom tupleD CA CB e_out e_in ∧
      f.1 ∉ section18InnerMsgs' input geom tupleD CB δin e_out ∧
      hEB_reads input geom tupleD CA CB e_out f.1 e_in)) ?_
  -- Per-candidate bound.
  have hsummand : ∀ f : {f // f ∈ P.toFinset},
      @Probability.eventProb (section18InnerInstance input geom tupleD e_out).Edge _
        (fun e_in =>
          hEB_sat input geom tupleD CA CB e_out e_in ∧
          f.1 ∉ section18InnerMsgs' input geom tupleD CB δin e_out ∧
          hEB_reads input geom tupleD CA CB e_out f.1 e_in)
        ≤ ((section18InnerMsgs' input geom tupleD CB δin e_out).length : ℝ)
            * geom.innerCodeRelativeDistance
          + geom.innerSoundnessConstant * δin :=
    fun f => hEB_Q_le'_new input geom tupleD CA CB hδin hδin1 e_out f.1
  -- Sum over candidates ≤ card · per-candidate bound.
  refine le_trans (Finset.sum_le_card_nsmul Finset.univ _ _ (fun f _ => hsummand f)) ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
  set X : ℝ := ((section18InnerMsgs' input geom tupleD CB δin e_out).length : ℝ)
        * geom.innerCodeRelativeDistance
      + geom.innerSoundnessConstant * δin with hX
  have hXnonneg : 0 ≤ X := by
    have h1 : (0 : ℝ) ≤ ((section18InnerMsgs' input geom tupleD CB δin e_out).length : ℝ)
        * geom.innerCodeRelativeDistance :=
      mul_nonneg (Nat.cast_nonneg _) geom.innerCodeRelativeDistance_nonneg
    have h2 : (0 : ℝ) ≤ geom.innerSoundnessConstant * δin :=
      mul_nonneg geom.innerSoundnessConstant_nonneg hδin0
    rw [hX]; linarith
  have hcard : (P.toFinset.card : ℝ) ≤ (P.length : ℝ) := by
    exact_mod_cast List.toFinset_card_le P
  refine le_trans (mul_le_mul_of_nonneg_right hcard hXnonneg) ?_
  rw [hX, mul_add]
  exact le_trans (add_le_add habs1 habs2) (le_of_eq (by ring))

end

end

/-- **The Prop-18.2 message-read identity** (soundness direction):
if the inner edge `e.2` reads the inner-source message `fin` and the outer edge `e.1` reads
`fout` (the outer reader being a right reader, its read depends only on
`innerMsgToOuterTarget fin`), then the composed edge `e` reads `messageTransport fout` at the
vertex queried slots.  Only this direction is used by the cover (`section18_cover`/`'`),
so the identity is stated as a single implication.  It is a hypothesis of the cover rather
than a `Section18Geometry` field because it mentions `section18ComposedGraph`, which is
defined after the geometry. -/
def Section18MessageReadIdentity (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded) : Prop :=
  ∀ (e : section18ComposedEdge input geom tupleD)
    (fin : input.inner.sourceDomain.Decoded)
    (fout : input.outer.sourceDomain.Decoded)
    (CAout : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded),
    ((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
          (section18InducedInnerCA input geom tupleD e.1 CA)
          (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin
        ∧ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
            CAout (fun _b_out => geom.innerMsgToOuterTarget fin) e.1 fout) →
      (∀ q : Fin input.outer.tupleArity,
        section18ComposedEval input geom tupleD e
            (CA ((section18ComposedGraph input geom tupleD).left e)) q
          = (geom.messageTransport fout).1
              (tupleD (section18ComposedTupleIndex input geom tupleD e) q))

/-- **The satisfaction bridge**: composed-satisfied ⟹ inner-induced-satisfied.
A hypothesis of the cover; `section18_satBridge` proves it from the definitions of the
composed and inner `proj`. -/
def Section18SatBridge (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded) : Prop :=
  ∀ (e : section18ComposedEdge input geom tupleD),
    (section18ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e →
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2

/-- **The satisfaction bridge holds for every assignment**: a
composed-satisfied edge is inner-induced-satisfied.  The inner reader's
`sat` is trivially true (`output_sat_trivial`), and the inner `proj` clause is *defeq* to
the composed `proj` clause (the composed `proj` is defined as the inner instance's `proj`
of the restricted label).  So `Section18SatBridge` holds at every `section18_cover`
call site. -/
theorem section18_satBridge (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded) :
    Section18SatBridge input geom tupleD CA CB := by
  intro e hsat
  exact ⟨input.inner.output_sat_trivial _ _ _, hsat.2⟩

/-- **The `Bad ⊆ U ∪ V` cover for the composed soundness.**
Every composed edge `e` that is composed-satisfied yet reads no composed message lies in
`U-event e ∨ V-event e` (U = the inner BAD₁∪BAD₂ event of `section18_UBound`; V = the
per-`i0` outer-closure event).  The hypotheses HRI/Hsat/CAoutOf/HCAsat/Hmemberbridge are
the paper's read identity, satisfaction bridge, σ-construction with the 18.4(a)
satisfaction, and intersection membership. -/
theorem section18_cover (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤ δ)
    (HRI : Section18MessageReadIdentity input geom tupleD CA CB)
    (Hsat : Section18SatBridge input geom tupleD CA CB)
    (CAoutOf : ℕ → ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded))
    (HCAsat : ∀ (e : section18ComposedEdge input geom tupleD) (i0 : ℕ)
        (fin : input.inner.sourceDomain.Decoded),
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin →
        fin = section18InnerMsgAt input geom tupleD dflt CB (δ := δ)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) i0 →
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) e.1)
    :
    ∀ e : section18ComposedEdge input geom tupleD,
      ((section18ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e ∧
        ∀ f, f ∈ section18ComposedMessages input geom tupleD dflt CB δ hδout hδ1 →
          ¬ ∀ q : Fin input.outer.tupleArity,
            section18ComposedEval input geom tupleD e
                (CA ((section18ComposedGraph input geom tupleD).left e)) q
              = f.1 (tupleD (section18ComposedTupleIndex input geom tupleD e) q)) →
      (((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
          ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
            ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
                (section18InducedInnerCA input geom tupleD e.1 CA)
                (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f)
        ∨ section18BAD2' input geom tupleD CA CB hδ hδ1 δ e)
      ∨ (∃ i0 ∈ List.range (section18InnerListLen input δ),
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) hδout hδ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := δ) i0) e.1 f) := by
  classical
  intro e hBad
  obtain ⟨hSatComposed, hNoMsg⟩ := hBad
  by_cases hU :
      (((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
          ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
            ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
                (section18InducedInnerCA input geom tupleD e.1 CA)
                (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f)
        ∨ section18BAD2' input geom tupleD CA CB hδ hδ1 δ e)
  · exact Or.inl hU
  refine Or.inr ?_
  rw [not_or] at hU
  obtain ⟨hNotBAD1, hNotBAD2⟩ := hU
  have hInnerSat :
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 := Hsat e hSatComposed
  have hReadsSome :
      ∃ f0, f0 ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 ∧
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
          (section18InducedInnerCA input geom tupleD e.1 CA)
          (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f0 := by
    by_contra hcon
    refine hNotBAD1 ⟨hInnerSat, fun f hf hreads => hcon ⟨f, hf, hreads⟩⟩
  obtain ⟨f0, hf0mem, hf0reads⟩ := hReadsSome
  have hf0inner : f0 ∈ section18InnerMsgs' input geom tupleD CB δ e.1 := by
    by_contra hf0notin
    exact hNotBAD2 ⟨hInnerSat, f0, hf0mem, hf0notin, hf0reads⟩
  obtain ⟨i0, hi0range, hf0eq⟩ :=
    section18_Hmemberbridge'_composed input geom tupleD dflt CB hδ hδ1 e f0 hf0inner
  refine ⟨i0, hi0range, ?_, ?_⟩
  · exact HCAsat e i0 f0 hf0reads hf0eq
  · intro fout hfout hOuterReads
    have hInnerReads :
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
          (section18InducedInnerCA input geom tupleD e.1 CA)
          (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f0 := hf0reads
    have hCBoutEq :
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
          (CAoutOf i0) (fun _b_out => geom.innerMsgToOuterTarget f0) e.1 fout := by
      have hval : section18CBoutAt input geom tupleD dflt CB (δ := δ) i0
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1)
          = geom.innerMsgToOuterTarget f0 := by
        unfold section18CBoutAt
        rw [hf0eq]
      unfold RightComposableEvaluationGraph.EdgeReadsUnder at hOuterReads ⊢
      rw [hval] at hOuterReads
      exact hOuterReads
    have hComposedReads :
        ∀ q : Fin input.outer.tupleArity,
          section18ComposedEval input geom tupleD e
              (CA ((section18ComposedGraph input geom tupleD).left e)) q
            = (geom.messageTransport fout).1
                (tupleD (section18ComposedTupleIndex input geom tupleD e) q) :=
      HRI e f0 fout (CAoutOf i0) ⟨hInnerReads, hCBoutEq⟩
    have hfoutMem : geom.messageTransport fout ∈
        section18ComposedMessages input geom tupleD dflt CB δ hδout hδ1 := by
      unfold section18ComposedMessages
      rw [List.mem_flatMap]
      refine ⟨i0, hi0range, ?_⟩
      rw [List.mem_map]
      exact ⟨fout, hfout, rfl⟩
    exact hNoMsg (geom.messageTransport fout) hfoutMem hComposedReads

/-- The two-threshold composed message list: for each inner index `i < l_in(δ_in')`, the outer
soundness list at the outer threshold `section18OuterThreshold input δ` for the outer-target
assignment `b_out ↦ innerMsgToOuterTarget (f_{b_out,i})` (inner list at `δ_in'`), transported
into the composed domain by `messageTransport`. -/
noncomputable def section18ComposedMessages' (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    (δ : ℝ)
    (hθout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤
      section18OuterThreshold input δ)
    (hθ1 : section18OuterThreshold input δ < 1) :
    List geom.composedDomain.Decoded :=
  (List.range (section18InnerListLen input (section18InnerThreshold' input δ))).flatMap (fun i =>
    ((section18_outerSoundnessStep input (geom.outerTuple input tupleD)
        (fun b_out => geom.innerMsgToOuterTarget
          ((input.inner.uniformMaps.listDecoder (fun b_in => CB (b_out, b_in)) (section18InnerThreshold' input δ)).getD i dflt))
        hθout hθ1).choose).map geom.messageTransport)

/--
The composed message list with the outer threshold
`δ_out = δ / (l_in * l_in^* + 1)` of the paper.  This is the list used by the two-index
Proposition 18.2/18.4 soundness cover.
-/
noncomputable def section18ComposedMessagesWithTargets (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    (δ : ℝ) {θ : ℝ}
    (hθout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤ θ)
    (hθ1 : θ < 1) :
    List geom.composedDomain.Decoded :=
  (List.range (section18InnerListLen input (section18InnerThreshold' input δ))).flatMap (fun i =>
    ((section18_outerSoundnessStep input (geom.outerTuple input tupleD)
        (fun b_out => geom.innerMsgToOuterTarget
          ((input.inner.uniformMaps.listDecoder (fun b_in => CB (b_out, b_in))
              (section18InnerThreshold' input δ)).getD i dflt))
        hθout hθ1).choose).map geom.messageTransport)

/-- The length inequality `⌈l_in(δ_in')⌉₊ · l_out(δ_out) ≤ (l_in(δ_in') + 1)·l_out(δ_out)` at
the two thresholds `δ_in' = section18InnerThreshold'` and `δ_out = section18OuterThreshold`. -/
theorem section18_listLen_product_le' (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
        * (input.outer.quality.listMax.bound (section18OuterThreshold input δ))
      ≤ (input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1)
        * input.outer.quality.listMax.bound (section18OuterThreshold input δ) := by
  have hθpos : 0 < section18OuterThreshold input δ := section18OuterThreshold_pos input hδ0
  have hθ1 : section18OuterThreshold input δ < 1 := section18OuterThreshold_lt_one input hδ0 hδ1
  have hin'0 : 0 < section18InnerThreshold' input δ := section18InnerThreshold'_pos input hδ0
  have hin'1 : section18InnerThreshold' input δ < 1 := section18InnerThreshold'_lt_one input hδ0 hδ1
  have hin_nn : 0 ≤ input.inner.quality.listMax.bound (section18InnerThreshold' input δ) :=
    le_of_lt (input.inner.quality.listMax.positive _ hin'0 hin'1)
  have hout_nn : 0 ≤ input.outer.quality.listMax.bound (section18OuterThreshold input δ) :=
    le_of_lt (input.outer.quality.listMax.positive (section18OuterThreshold input δ) hθpos hθ1)
  have hceil : (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
      ≤ input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1 := by
    unfold section18InnerListLen
    exact le_of_lt (Nat.ceil_lt_add_one hin_nn)
  exact mul_le_mul_of_nonneg_right hceil hout_nn

/-- The two-threshold composed message list `section18ComposedMessages'` has length at most
`(l_in(δ_in') + 1)·l_out(δ_out)`. -/
theorem section18ComposedMessages_length_le' (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ}
    (hθout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤
      section18OuterThreshold input δ)
    (hθ1 : section18OuterThreshold input δ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((section18ComposedMessages' input geom tupleD dflt CB δ hθout hθ1).length : ℝ)
      ≤ (input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1)
        * input.outer.quality.listMax.bound (section18OuterThreshold input δ) := by
  classical
  have hqe := input.outer.output_quality_eq (geom.outerTuple input tupleD)
  have hbound : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.listMax.bound
        (section18OuterThreshold input δ)
      = input.outer.quality.listMax.bound (section18OuterThreshold input δ) := by rw [hqe]
  rw [section18ComposedMessages', List.length_flatMap]
  have hpiece : ∀ i,
      ((((section18_outerSoundnessStep input (geom.outerTuple input tupleD)
          (fun b_out => geom.innerMsgToOuterTarget
            ((input.inner.uniformMaps.listDecoder (fun b_in => CB (b_out, b_in)) (section18InnerThreshold' input δ)).getD i dflt))
          hθout hθ1).choose).map geom.messageTransport).length : ℝ)
        ≤ input.outer.quality.listMax.bound (section18OuterThreshold input δ) := by
    intro i
    rw [List.length_map]
    have h := (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
        (fun b_out => geom.innerMsgToOuterTarget
          ((input.inner.uniformMaps.listDecoder (fun b_in => CB (b_out, b_in)) (section18InnerThreshold' input δ)).getD i dflt))
        hθout hθ1).choose_spec.1
    exact le_of_le_of_eq h hbound
  calc ((List.map (fun i =>
            (((section18_outerSoundnessStep input (geom.outerTuple input tupleD)
              (fun b_out => geom.innerMsgToOuterTarget
                ((input.inner.uniformMaps.listDecoder (fun b_in => CB (b_out, b_in)) (section18InnerThreshold' input δ)).getD i dflt))
              hθout hθ1).choose).map geom.messageTransport).length)
          (List.range (section18InnerListLen input (section18InnerThreshold' input δ)))).sum : ℝ)
      ≤ (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
          * (input.outer.quality.listMax.bound (section18OuterThreshold input δ)) :=
        section18_listSum_le _ _ _ hpiece
    _ ≤ (input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1)
          * input.outer.quality.listMax.bound (section18OuterThreshold input δ) :=
        section18_listLen_product_le' input hδ0 hδ1

/-- The length inequality of `section18_listLen_product_le'` with the two-index outer threshold
`section18OuterThresholdWithTargets`. -/
theorem section18_listLen_product_le_withTargets
    (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
        * (input.outer.quality.listMax.bound (section18OuterThresholdWithTargets input δ))
      ≤ section18ComposedListMaxWithTargetsBound input δ := by
  unfold section18ComposedListMaxWithTargetsBound
  have hθpos : 0 < section18OuterThresholdWithTargets input δ :=
    section18OuterThresholdWithTargets_pos input hδ0
  have hθ1 : section18OuterThresholdWithTargets input δ < 1 :=
    section18OuterThresholdWithTargets_lt_one input hδ0 hδ1
  have hin'0 : 0 < section18InnerThreshold' input δ :=
    section18InnerThreshold'_pos input hδ0
  have hin'1 : section18InnerThreshold' input δ < 1 :=
    section18InnerThreshold'_lt_one input hδ0 hδ1
  have hin_nn : 0 ≤ input.inner.quality.listMax.bound (section18InnerThreshold' input δ) :=
    le_of_lt (input.inner.quality.listMax.positive _ hin'0 hin'1)
  have hout_nn :
      0 ≤ input.outer.quality.listMax.bound (section18OuterThresholdWithTargets input δ) :=
    le_of_lt (input.outer.quality.listMax.positive
      (section18OuterThresholdWithTargets input δ) hθpos hθ1)
  have hceil : (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
      ≤ input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1 := by
    unfold section18InnerListLen
    exact le_of_lt (Nat.ceil_lt_add_one hin_nn)
  exact mul_le_mul_of_nonneg_right hceil hout_nn

/-- The composed message list `section18ComposedMessagesWithTargets`, built at an admissible
outer threshold `θ`, has length at most `(l_in(δ_in') + 1)·l_out(θ)`. -/
theorem section18ComposedMessagesWithTargets_length_le
    (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} {θ : ℝ}
    (hθout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤ θ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((section18ComposedMessagesWithTargets input geom tupleD dflt CB δ hθout hθ1).length : ℝ)
      ≤ (input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1)
          * input.outer.quality.listMax.bound θ := by
  classical
  have hqe := input.outer.output_quality_eq (geom.outerTuple input tupleD)
  have hbound : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.listMax.bound θ
      = input.outer.quality.listMax.bound θ := by
    rw [hqe]
  rw [section18ComposedMessagesWithTargets, List.length_flatMap]
  have hpiece : ∀ i,
      ((((section18_outerSoundnessStep input (geom.outerTuple input tupleD)
          (fun b_out => geom.innerMsgToOuterTarget
            ((input.inner.uniformMaps.listDecoder (fun b_in => CB (b_out, b_in))
              (section18InnerThreshold' input δ)).getD i dflt))
          hθout hθ1).choose).map geom.messageTransport).length : ℝ)
        ≤ input.outer.quality.listMax.bound θ := by
    intro i
    rw [List.length_map]
    have h := (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
        (fun b_out => geom.innerMsgToOuterTarget
          ((input.inner.uniformMaps.listDecoder (fun b_in => CB (b_out, b_in))
            (section18InnerThreshold' input δ)).getD i dflt))
        hθout hθ1).choose_spec.1
    exact le_of_le_of_eq h hbound
  calc ((List.map (fun i =>
            (((section18_outerSoundnessStep input (geom.outerTuple input tupleD)
              (fun b_out => geom.innerMsgToOuterTarget
                ((input.inner.uniformMaps.listDecoder (fun b_in => CB (b_out, b_in))
                  (section18InnerThreshold' input δ)).getD i dflt))
              hθout hθ1).choose).map geom.messageTransport).length)
          (List.range (section18InnerListLen input
            (section18InnerThreshold' input δ)))).sum : ℝ)
      ≤ (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
          * input.outer.quality.listMax.bound θ :=
        section18_listSum_le _ _ _ hpiece
    _ ≤ (input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1)
          * input.outer.quality.listMax.bound θ := by
        have hLcast : (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
            ≤ input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1 := by
          unfold section18InnerListLen
          exact le_of_lt (Nat.ceil_lt_add_one
            (le_of_lt (input.inner.quality.listMax.positive _
              (section18InnerThreshold'_pos input hδ0)
              (section18InnerThreshold'_lt_one input hδ0 hδ1))))
        exact mul_le_mul_of_nonneg_right hLcast
          (le_of_lt (input.outer.quality.listMax.positive θ hθ0 hθ1))

/-- The `Bad ⊆ U ∪ V` cover of `section18_cover`, with the outer list-decoding step of the
`V`-event run at the outer threshold `δ_out = section18OuterThreshold input δ` and the inner list
at `δ_in'`. -/
theorem section18_cover' (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hθout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤
      section18OuterThreshold input δ)
    (hθ1 : section18OuterThreshold input δ < 1)
    (hδin' : input.inner.quality.deltaMin ≤ section18InnerThreshold' input δ)
    (HRI : Section18MessageReadIdentity input geom tupleD CA CB)
    (Hsat : Section18SatBridge input geom tupleD CA CB)
    (CAoutOf : ℕ → ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded))
    (HCAsat : ∀ (e : section18ComposedEdge input geom tupleD) (i0 : ℕ)
        (fin : input.inner.sourceDomain.Decoded),
        fin ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin →
        fin = section18InnerMsgAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) i0 →
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1)
    :
    ∀ e : section18ComposedEdge input geom tupleD,
      ((section18ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e ∧
        ∀ f, f ∈ section18ComposedMessages' input geom tupleD dflt CB δ hθout hθ1 →
          ¬ ∀ q : Fin input.outer.tupleArity,
            section18ComposedEval input geom tupleD e
                (CA ((section18ComposedGraph input geom tupleD).left e)) q
              = f.1 (tupleD (section18ComposedTupleIndex input geom tupleD e) q)) →
      (((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
          ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
            ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
                (section18InducedInnerCA input geom tupleD e.1 CA)
                (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f)
        ∨ section18BAD2' input geom tupleD CA CB hδ hδ1 (section18InnerThreshold' input δ) e)
      ∨ (∃ i0 ∈ List.range (section18InnerListLen input (section18InnerThreshold' input δ)),
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) hθout hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1 f) := by
  classical
  intro e hBad
  obtain ⟨hSatComposed, hNoMsg⟩ := hBad
  by_cases hU :
      (((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
          ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
            ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
                (section18InducedInnerCA input geom tupleD e.1 CA)
                (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f)
        ∨ section18BAD2' input geom tupleD CA CB hδ hδ1 (section18InnerThreshold' input δ) e)
  · exact Or.inl hU
  refine Or.inr ?_
  rw [not_or] at hU
  obtain ⟨hNotBAD1, hNotBAD2⟩ := hU
  have hInnerSat :
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 := Hsat e hSatComposed
  have hReadsSome :
      ∃ f0, f0 ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 ∧
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
          (section18InducedInnerCA input geom tupleD e.1 CA)
          (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f0 := by
    by_contra hcon
    refine hNotBAD1 ⟨hInnerSat, fun f hf hreads => hcon ⟨f, hf, hreads⟩⟩
  obtain ⟨f0, hf0mem, hf0reads⟩ := hReadsSome
  have hf0inner : f0 ∈ section18InnerMsgs' input geom tupleD CB (section18InnerThreshold' input δ) e.1 := by
    by_contra hf0notin
    exact hNotBAD2 ⟨hInnerSat, f0, hf0mem, hf0notin, hf0reads⟩
  have hδpos : 0 < δ := lt_of_lt_of_le (section18ComposedQuality input).deltaMin_pos hδ
  obtain ⟨i0, hi0range, hf0eq⟩ :=
    section18_Hmemberbridge' input geom tupleD dflt CB hδin'
      (section18InnerThreshold'_lt_one input hδpos hδ1) e.1 f0 hf0inner
  refine ⟨i0, hi0range, ?_, ?_⟩
  · exact HCAsat e i0 f0 hf0mem hf0reads hf0eq
  · intro fout hfout hOuterReads
    have hInnerReads :
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
          (section18InducedInnerCA input geom tupleD e.1 CA)
          (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f0 := hf0reads
    have hCBoutEq :
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
          (CAoutOf i0) (fun _b_out => geom.innerMsgToOuterTarget f0) e.1 fout := by
      have hval : section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1)
          = geom.innerMsgToOuterTarget f0 := by
        unfold section18CBoutAt
        rw [hf0eq]
      unfold RightComposableEvaluationGraph.EdgeReadsUnder at hOuterReads ⊢
      rw [hval] at hOuterReads
      exact hOuterReads
    have hComposedReads :
        ∀ q : Fin input.outer.tupleArity,
          section18ComposedEval input geom tupleD e
              (CA ((section18ComposedGraph input geom tupleD).left e)) q
            = (geom.messageTransport fout).1
                (tupleD (section18ComposedTupleIndex input geom tupleD e) q) :=
      HRI e f0 fout (CAoutOf i0) ⟨hInnerReads, hCBoutEq⟩
    have hfoutMem : geom.messageTransport fout ∈
        section18ComposedMessages' input geom tupleD dflt CB δ hθout hθ1 := by
      unfold section18ComposedMessages'
      rw [List.mem_flatMap]
      refine ⟨i0, hi0range, ?_⟩
      rw [List.mem_map]
      exact ⟨fout, hfout, rfl⟩
    exact hNoMsg (geom.messageTransport fout) hfoutMem hComposedReads

/--
**Two-index cover** for Proposition 18.2/18.4, as in the paper.

Unlike `section18_cover'`, this version does not require a single deterministic
target assignment per inner index (which need not exist).  It allows a Tree-Path
unexplained bad event and, outside that event, produces the paper's two indices
`i0 ∈ [l_in]` and `j0 ∈ [l_in^*]`.
-/
theorem section18_cover_twoIndex
    (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CA : (section18ComposedGraph input geom tupleD).A →
      (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    {θ : ℝ}
    (hθout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin ≤ θ)
    (hθ1 : θ < 1)
    (hδin' : input.inner.quality.deltaMin ≤ section18InnerThreshold' input δ)
    (HRI : Section18MessageReadIdentity input geom tupleD CA CB)
    (Hsat : Section18SatBridge input geom tupleD CA CB)
    (CAoutOf : ℕ → ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded))
    (targetUnexplained : section18ComposedEdge input geom tupleD → Prop)
    (HTarget : ∀ (e : section18ComposedEdge input geom tupleD) (i0 : ℕ)
        (fin : input.inner.sourceDomain.Decoded),
        (section18ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e →
        fin ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin →
        fin = section18InnerMsgAt input geom tupleD dflt CB
            (δ := section18InnerThreshold' input δ)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) i0 →
        (section18InnerGeneric input
            (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 →
        ¬ targetUnexplained e →
        ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            (CAoutOf j0)
            (section18CBoutAt input geom tupleD dflt CB
              (δ := section18InnerThreshold' input δ) i0) e.1) :
    ∀ e : section18ComposedEdge input geom tupleD,
      ((section18ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e ∧
        ∀ f, f ∈ section18ComposedMessagesWithTargets input geom tupleD dflt CB δ hθout hθ1 →
          ¬ ∀ q : Fin input.outer.tupleArity,
            section18ComposedEval input geom tupleD e
                (CA ((section18ComposedGraph input geom tupleD).left e)) q
              = f.1 (tupleD (section18ComposedTupleIndex input geom tupleD e) q)) →
      ((((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
          ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
            ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
                (section18InducedInnerCA input geom tupleD e.1 CA)
                (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f)
        ∨ section18BAD2' input geom tupleD CA CB hδ hδ1
            (section18InnerThreshold' input δ) e)
        ∨ targetUnexplained e)
      ∨ (∃ i0 ∈ List.range (section18InnerListLen input (section18InnerThreshold' input δ)),
          ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
            (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf j0)
              (section18CBoutAt input geom tupleD dflt CB
                (δ := section18InnerThreshold' input δ) i0) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB
                          (δ := section18InnerThreshold' input δ) i0) hθout hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf j0)
                  (section18CBoutAt input geom tupleD dflt CB
                    (δ := section18InnerThreshold' input δ) i0) e.1 f) := by
  classical
  intro e hBad
  obtain ⟨hSatComposed, hNoMsg⟩ := hBad
  by_cases hU :
      (((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
          ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
            ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
                (section18InducedInnerCA input geom tupleD e.1 CA)
                (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f)
        ∨ section18BAD2' input geom tupleD CA CB hδ hδ1
            (section18InnerThreshold' input δ) e)
  · exact Or.inl (Or.inl hU)
  rw [not_or] at hU
  obtain ⟨hNotBAD1, hNotBAD2⟩ := hU
  have hInnerSat :
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 := Hsat e hSatComposed
  have hReadsSome :
      ∃ f0, f0 ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 ∧
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
          (section18InducedInnerCA input geom tupleD e.1 CA)
          (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f0 := by
    by_contra hcon
    refine hNotBAD1 ⟨hInnerSat, fun f hf hreads => hcon ⟨f, hf, hreads⟩⟩
  obtain ⟨f0, hf0mem, hf0reads⟩ := hReadsSome
  have hf0inner : f0 ∈
      section18InnerMsgs' input geom tupleD CB (section18InnerThreshold' input δ) e.1 := by
    by_contra hf0notin
    exact hNotBAD2 ⟨hInnerSat, f0, hf0mem, hf0notin, hf0reads⟩
  have hδpos : 0 < δ := lt_of_lt_of_le (section18ComposedQuality input).deltaMin_pos hδ
  obtain ⟨i0, hi0range, hf0eq⟩ :=
    section18_Hmemberbridge' input geom tupleD dflt CB hδin'
      (section18InnerThreshold'_lt_one input hδpos hδ1) e.1 f0 hf0inner
  by_cases hTargetBad : targetUnexplained e
  · exact Or.inl (Or.inr hTargetBad)
  obtain ⟨j0, hj0range, hOuterSat⟩ :=
    HTarget e i0 f0 hSatComposed hf0mem hf0reads hf0eq hInnerSat hTargetBad
  refine Or.inr ⟨i0, hi0range, j0, hj0range, hOuterSat, ?_⟩
  intro fout hfout hOuterReads
  have hInnerReads :
      (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f0 := hf0reads
  have hCBoutEq :
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
        (CAoutOf j0) (fun _b_out => geom.innerMsgToOuterTarget f0) e.1 fout := by
    have hval : section18CBoutAt input geom tupleD dflt CB
          (δ := section18InnerThreshold' input δ) i0
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1)
        = geom.innerMsgToOuterTarget f0 := by
      unfold section18CBoutAt
      rw [hf0eq]
    unfold RightComposableEvaluationGraph.EdgeReadsUnder at hOuterReads ⊢
    rw [hval] at hOuterReads
    exact hOuterReads
  have hComposedReads :
      ∀ q : Fin input.outer.tupleArity,
        section18ComposedEval input geom tupleD e
            (CA ((section18ComposedGraph input geom tupleD).left e)) q
          = (geom.messageTransport fout).1
              (tupleD (section18ComposedTupleIndex input geom tupleD e) q) :=
    HRI e f0 fout (CAoutOf j0) ⟨hInnerReads, hCBoutEq⟩
  have hfoutMem : geom.messageTransport fout ∈
      section18ComposedMessagesWithTargets input geom tupleD dflt CB δ hθout hθ1 := by
    unfold section18ComposedMessagesWithTargets
    rw [List.mem_flatMap]
    refine ⟨i0, hi0range, ?_⟩
    rw [List.mem_map]
    exact ⟨fout, hfout, rfl⟩
  exact hNoMsg (geom.messageTransport fout) hfoutMem hComposedReads

/-- **The read law of the composed graph** (curried form of `Section18MessageReadIdentity`): if
the inner edge `e.2` reads `fin` and the outer edge `e.1` reads `fout` against the constant
outer-target assignment `innerMsgToOuterTarget fin`, then the composed evaluation at `e` agrees
with `messageTransport fout` at every vertex query position.  `section18_messageReadIdentity`
derives the message-read identity from it. -/
def Section18ReadBridge (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded) : Prop :=
  ∀ (e : section18ComposedEdge input geom tupleD)
    (fin : input.inner.sourceDomain.Decoded)
    (fout : input.outer.sourceDomain.Decoded)
    (CAout : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded),
    (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin →
    (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
        CAout (fun _b_out => geom.innerMsgToOuterTarget fin) e.1 fout →
    ∀ q : Fin input.outer.tupleArity,
      section18ComposedEval input geom tupleD e
          (CA ((section18ComposedGraph input geom tupleD).left e)) q
        = (geom.messageTransport fout).1
            (tupleD (section18ComposedTupleIndex input geom tupleD e) q)

/-- The read law `Section18ReadBridge` implies the message-read identity
`Section18MessageReadIdentity` (they differ only by currying). -/
theorem section18_messageReadIdentity (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    (HRB : Section18ReadBridge input geom tupleD CA CB) :
    Section18MessageReadIdentity input geom tupleD CA CB := by
  intro e fin fout CAout
  rintro ⟨hInner, hOuter⟩ q
  exact HRB e fin fout CAout hInner hOuter q

-- The §9 target-satisfaction family and absorption.
/-- The target-outer-assignment satisfying family (∃ CAoutOf, HCAsat),
at the inner-list-index threshold `δ`. -/
def Section18OuterTargetSat' (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    {δin : ℝ} : Prop :=
  ∀ (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (dflt : input.inner.sourceDomain.Decoded),
    ∃ CAoutOf : ℕ → ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
        (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded),
      ∀ (e : section18ComposedEdge input geom tupleD) (i0 : ℕ)
        (fin : input.inner.sourceDomain.Decoded),
        fin ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin →
        fin = section18InnerMsgAt input geom tupleD dflt CB (δ := δin)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) i0 →
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := δin) i0) e.1

/--
Target-outer assignments for Proposition 18.2/18.4, as in the paper.

For each `CA`, construct the target outer assignments `C_Aout,j0` and a Tree-Path
unexplained bad event.  The event has probability at most the ambient confidence `δ`;
outside it, any edge that survives BAD1/BAD2 and reads the `i0`-th inner message has
some satisfying target outer assignment index `j0 ∈ [l_in^*]`.
-/
def Section18OuterTargetSatWithUnexplained
    (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    {δin : ℝ} : Prop :=
  ∀ (CA : (section18ComposedGraph input geom tupleD).A →
      (section18ComposedSigmaA input).Decoded)
    (dflt : input.inner.sourceDomain.Decoded),
    ∃ (CAoutOf : ℕ → ((input.outer.instanceOf
          (geom.outerTuple input tupleD)).evalGraph.graph.A →
        (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded))
      (targetUnexplained : section18ComposedEdge input geom tupleD → Prop),
      @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
          (section18ComposedGraph input geom tupleD).fintypeEdge
          targetUnexplained ≤ δ ∧
        ∀ (e : section18ComposedEdge input geom tupleD) (i0 : ℕ)
          (fin : input.inner.sourceDomain.Decoded),
          (section18ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e →
          fin ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
          (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
              (section18InducedInnerCA input geom tupleD e.1 CA)
              (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin →
          fin = section18InnerMsgAt input geom tupleD dflt CB (δ := δin)
              ((input.outer.instanceOf
                (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) i0 →
          (section18InnerGeneric input
              (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
              (section18InducedInnerCA input geom tupleD e.1 CA)
              (section18InducedInnerCB input geom tupleD e.1 CB) e.2 →
          ¬ targetUnexplained e →
          ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
            (input.outer.instanceOf
              (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf j0)
              (section18CBoutAt input geom tupleD dflt CB (δ := δin) i0) e.1

/-- The §9 outer-threshold-admissibility field `outer.deltaMin ≤ δ_out`. -/
def Section18OuterThresholdAdmissible' (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    {δ : ℝ} : Prop :=
  (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin
    ≤ section18OuterThreshold input δ

/-- The §18 outer-threshold admissibility with the satisfaction-step
target-assignment factor `l_in^*` included in `δ_out`. -/
def Section18OuterThresholdWithTargetsAdmissible' (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    {δ : ℝ} : Prop :=
  (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin
    ≤ section18OuterThresholdWithTargets input δ

/-- The §9 absorption hypothesis `habs1`: the `l'_in·l_in·ρ ≤ δ` distance setting at the
inner threshold `δin`, for every outer edge.  The companion `habs2`
(`l'_in·innerSC·δin ≤ innerSC·δ`) holds at `δin = section18InnerThreshold' input δ`
(via `section18InnerThreshold'_absorption`), so it is not part of this hypothesis. -/
def Section18OuterAbsorptionBundle' (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    {δin : ℝ} : Prop :=
  ∀ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
      ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
        (((section18InnerMsgs' input geom tupleD CB δin e_out).length : ℝ)
          * geom.innerCodeRelativeDistance) ≤ δ

/-- **Soundness core of Lemma 18.1** (single-index form): given the read identity, the
outer-threshold admissibility, the target-satisfaction family and the absorption `habs1`, there is
a composed message list of length `≤ (section18ComposedListMax' input).bound δ` such that, for
every left assignment, the probability that a composed edge is satisfied but reads none of the
messages is at most `((2·innerSC + 2) + outerSC)·δ`. -/
theorem section18_soundnessCore' (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδin' : input.inner.quality.deltaMin ≤ section18InnerThreshold' input δ)
    (hAdm : Section18OuterThresholdAdmissible' input geom tupleD (δ := δ))
    (HRI : ∀ CA, Section18MessageReadIdentity input geom tupleD CA CB)
    (Houter : Section18OuterTargetSat' input geom tupleD CB hδ hδ1
      (δin := section18InnerThreshold' input δ))
    (hAbs : ∀ CA, Section18OuterAbsorptionBundle' input geom tupleD CA CB hδ hδ1
      (δin := section18InnerThreshold' input δ)) :
    ∃ messages : List geom.composedDomain.Decoded,
      (messages.length : ℝ) ≤ (section18ComposedListMax' input).bound δ ∧
        ∀ CA : (section18ComposedGraph input geom tupleD).A →
            (section18ComposedSigmaA input).Decoded,
          @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
              (section18ComposedGraph input geom tupleD).fintypeEdge
            (fun e => (section18ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e ∧
              ∀ f, f ∈ messages → ¬ ∀ j : Fin input.outer.tupleArity,
                section18ComposedEval input geom tupleD e
                    (CA ((section18ComposedGraph input geom tupleD).left e)) j
                  = f.1 (tupleD (section18ComposedTupleIndex input geom tupleD e) j))
            ≤ ((2 * geom.innerSoundnessConstant + 2) +
                (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant) * δ := by
  classical
  have hδpos : 0 < δ := lt_of_lt_of_le (section18ComposedQuality input).deltaMin_pos hδ
  have hθ1 : section18OuterThreshold input δ < 1 := section18OuterThreshold_lt_one input hδpos hδ1
  have hSC0 : (0 : ℝ) ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
  -- The message list at δ_out and its length bound.
  refine ⟨section18ComposedMessages' input geom tupleD dflt CB δ hAdm hθ1,
    section18ComposedMessages_length_le' input geom tupleD dflt CB hAdm hθ1 hδpos hδ1, ?_⟩
  intro CA
  -- Obtain the outer target satisfying family (at the inner threshold δ_in').
  obtain ⟨CAoutOf, HCAsat⟩ := Houter CA dflt
  -- Cover: Bad e ⟹ U-event e ∨ V-event e.
  have hcover := section18_cover' input geom tupleD dflt CA CB hδ hδ1 hAdm hθ1 hδin'
    (HRI CA) (section18_satBridge input geom tupleD CA CB) CAoutOf HCAsat
  refine le_trans (Probability.eventProb_mono hcover) ?_
  refine le_trans (Probability.eventProb_or_le _ _) ?_
  -- U-side ≤ ((innerSC+1)+(1+innerSC))·δ.
  have hU :
      @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
          (section18ComposedGraph input geom tupleD).fintypeEdge
        (fun e =>
          ((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
              (section18InducedInnerCA input geom tupleD e.1 CA)
              (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
            ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
              ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
                  (section18InducedInnerCA input geom tupleD e.1 CA)
                  (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f)
          ∨ section18BAD2' input geom tupleD CA CB hδ hδ1 (section18InnerThreshold' input δ) e)
        ≤ ((geom.innerSoundnessConstant + 1) + (1 + geom.innerSoundnessConstant)) * δ := by
    have habs1 := hAbs CA
    refine section18_UBound input geom tupleD CA CB hδ hδ1
      (1 + geom.innerSoundnessConstant) (by linarith)
      (fun e => section18BAD2' input geom tupleD CA CB hδ hδ1 (section18InnerThreshold' input δ) e) ?_
    intro e_out
    -- `habs2` at δ_in': l'_in·innerSC·δ_in' ≤ innerSC·(l'_in·δ_in') ≤ innerSC·δ.
    have habs2 :
        ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
            (geom.innerSoundnessConstant * section18InnerThreshold' input δ)
          ≤ geom.innerSoundnessConstant * δ := by
      have hLN : ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ)
          ≤ (section18ProjLenBoundGlobal input δ : ℝ) :=
        section18ProjList_len_le_global input geom tupleD CA CB hδ hδ1 e_out
      have hin'0 : 0 < section18InnerThreshold' input δ := section18InnerThreshold'_pos input hδpos
      have hgabs : (section18ProjLenBoundGlobal input δ : ℝ) * section18InnerThreshold' input δ ≤ δ :=
        section18InnerThreshold'_absorption input hδpos
      calc ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
              (geom.innerSoundnessConstant * section18InnerThreshold' input δ)
          = geom.innerSoundnessConstant *
              (((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ)
                * section18InnerThreshold' input δ) := by ring
        _ ≤ geom.innerSoundnessConstant *
              ((section18ProjLenBoundGlobal input δ : ℝ) * section18InnerThreshold' input δ) := by
              apply mul_le_mul_of_nonneg_left _ hSC0
              exact mul_le_mul_of_nonneg_right hLN (le_of_lt hin'0)
        _ ≤ geom.innerSoundnessConstant * δ := mul_le_mul_of_nonneg_left hgabs hSC0
    exact section18_hEB' input geom tupleD CA CB hδ hδ1 hδin'
      (section18InnerThreshold'_lt_one input hδpos hδ1) e_out (habs1 e_out) habs2
  -- V-side ≤ outerSC·δ (inner-list union range at δ_in', reabsorbed by δ_out).
  have hV :
      @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
          (section18ComposedGraph input geom tupleD).fintypeEdge
        (fun e => ∃ i0 ∈ List.range (section18InnerListLen input (section18InnerThreshold' input δ)),
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) hAdm hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1 f)
        ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * δ :=
    section18_VBound input geom tupleD dflt CB hδpos hθ1 hAdm CAoutOf
  refine le_trans (add_le_add hU hV) (le_of_eq ?_)
  ring

/--
Two-index Section 18 soundness core, as in the paper.

Compared with `section18_soundnessCore'`, this theorem uses
`Section18OuterTargetSatWithUnexplained`, the target-indexed cover
`section18_cover_twoIndex`, and the two-index V-bound.  The extra Tree-Path
unexplained event is kept explicit and contributes the additional `+ 1` in the
soundness constant.
-/
theorem section18_soundnessCoreWithTargets
    (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδin' : input.inner.quality.deltaMin ≤ section18InnerThreshold' input δ)
    (hAdm : Section18OuterThresholdWithTargetsAdmissible' input geom tupleD (δ := δ))
    (HRI : ∀ CA, Section18MessageReadIdentity input geom tupleD CA CB)
    (Houter : Section18OuterTargetSatWithUnexplained input geom tupleD CB hδ hδ1
      (δin := section18InnerThreshold' input δ))
    (hAbs : ∀ CA, Section18OuterAbsorptionBundle' input geom tupleD CA CB hδ hδ1
      (δin := section18InnerThreshold' input δ)) :
    ∃ messages : List geom.composedDomain.Decoded,
      (messages.length : ℝ) ≤ section18ComposedListMaxWithTargetsBound input δ ∧
        ∀ CA : (section18ComposedGraph input geom tupleD).A →
            (section18ComposedSigmaA input).Decoded,
          @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
              (section18ComposedGraph input geom tupleD).fintypeEdge
            (fun e => (section18ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e ∧
              ∀ f, f ∈ messages → ¬ ∀ j : Fin input.outer.tupleArity,
                section18ComposedEval input geom tupleD e
                    (CA ((section18ComposedGraph input geom tupleD).left e)) j
                  = f.1 (tupleD (section18ComposedTupleIndex input geom tupleD e) j))
            ≤ (((2 * geom.innerSoundnessConstant + 2) + 1) +
                (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant) * δ := by
  classical
  have hδpos : 0 < δ := lt_of_lt_of_le (section18ComposedQuality input).deltaMin_pos hδ
  have hθ1 : section18OuterThresholdWithTargets input δ < 1 :=
    section18OuterThresholdWithTargets_lt_one input hδpos hδ1
  have hSC0 : (0 : ℝ) ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
  refine ⟨section18ComposedMessagesWithTargets input geom tupleD dflt CB δ hAdm hθ1,
    section18ComposedMessagesWithTargets_length_le input geom tupleD dflt CB hAdm
      (section18OuterThresholdWithTargets_pos input hδpos) hθ1 hδpos hδ1, ?_⟩
  intro CA
  obtain ⟨CAoutOf, targetUnexplained, hTargetProb, HTarget⟩ := Houter CA dflt
  have hcover := section18_cover_twoIndex input geom tupleD dflt CA CB hδ hδ1
    hAdm hθ1 hδin' (HRI CA) (section18_satBridge input geom tupleD CA CB)
    CAoutOf targetUnexplained HTarget
  refine le_trans (Probability.eventProb_mono hcover) ?_
  refine le_trans (Probability.eventProb_or_le _ _) ?_
  have hU :
      @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
          (section18ComposedGraph input geom tupleD).fintypeEdge
        (fun e =>
          ((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
              (section18InducedInnerCA input geom tupleD e.1 CA)
              (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
            ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
              ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
                  (section18InducedInnerCA input geom tupleD e.1 CA)
                  (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f)
          ∨ section18BAD2' input geom tupleD CA CB hδ hδ1 (section18InnerThreshold' input δ) e)
        ≤ ((geom.innerSoundnessConstant + 1) + (1 + geom.innerSoundnessConstant)) * δ := by
    have habs1 := hAbs CA
    refine section18_UBound input geom tupleD CA CB hδ hδ1
      (1 + geom.innerSoundnessConstant) (by linarith)
      (fun e => section18BAD2' input geom tupleD CA CB hδ hδ1
        (section18InnerThreshold' input δ) e) ?_
    intro e_out
    have habs2 :
        ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
            (geom.innerSoundnessConstant * section18InnerThreshold' input δ)
          ≤ geom.innerSoundnessConstant * δ := by
      have hLN : ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ)
          ≤ (section18ProjLenBoundGlobal input δ : ℝ) :=
        section18ProjList_len_le_global input geom tupleD CA CB hδ hδ1 e_out
      have hin'0 : 0 < section18InnerThreshold' input δ :=
        section18InnerThreshold'_pos input hδpos
      have hgabs : (section18ProjLenBoundGlobal input δ : ℝ) *
          section18InnerThreshold' input δ ≤ δ :=
        section18InnerThreshold'_absorption input hδpos
      calc ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
              (geom.innerSoundnessConstant * section18InnerThreshold' input δ)
          = geom.innerSoundnessConstant *
              (((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ)
                * section18InnerThreshold' input δ) := by ring
        _ ≤ geom.innerSoundnessConstant *
              ((section18ProjLenBoundGlobal input δ : ℝ) * section18InnerThreshold' input δ) := by
              apply mul_le_mul_of_nonneg_left _ hSC0
              exact mul_le_mul_of_nonneg_right hLN (le_of_lt hin'0)
        _ ≤ geom.innerSoundnessConstant * δ := mul_le_mul_of_nonneg_left hgabs hSC0
    exact section18_hEB' input geom tupleD CA CB hδ hδ1 hδin'
      (section18InnerThreshold'_lt_one input hδpos hδ1) e_out (habs1 e_out) habs2
  have hA :
      @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
          (section18ComposedGraph input geom tupleD).fintypeEdge
        (fun e =>
          (((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
              (section18InducedInnerCA input geom tupleD e.1 CA)
              (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
            ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
              ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
                  (section18InducedInnerCA input geom tupleD e.1 CA)
                  (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f)
          ∨ section18BAD2' input geom tupleD CA CB hδ hδ1
              (section18InnerThreshold' input δ) e)
          ∨ targetUnexplained e)
        ≤ ((geom.innerSoundnessConstant + 1) + (1 + geom.innerSoundnessConstant)) * δ
            + δ := by
    refine le_trans (Probability.eventProb_or_le _ _) ?_
    exact add_le_add hU hTargetProb
  have hV :
      @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
          (section18ComposedGraph input geom tupleD).fintypeEdge
        (fun e => ∃ i0 ∈ List.range
            (section18InnerListLen input (section18InnerThreshold' input δ)),
          ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
            (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf j0)
              (section18CBoutAt input geom tupleD dflt CB
                (δ := section18InnerThreshold' input δ) i0) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB
                          (δ := section18InnerThreshold' input δ) i0) hAdm hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf j0)
                  (section18CBoutAt input geom tupleD dflt CB
                    (δ := section18InnerThreshold' input δ) i0) e.1 f)
        ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * δ :=
    section18_VBound_twoIndex input geom tupleD dflt CB hδpos hθ1 hAdm CAoutOf
  refine le_trans (add_le_add hA hV) (le_of_eq ?_)
  ring


/-- **§18 inner-threshold admissibility** (paper: "set `δ_min,in`
small enough that `δ_in ≥ δ_min,in`").  From the composed `δ_min ≤ δ`, the leading
inner-threshold smallness component `(δ_min,in · (c_in + 2))^c ≤ δ` plus the smallness
`δ_min,in · (c_in + 2) < 1` give `δ_min,in · (c_in + 2) ≤ δ^(2·e_in + 2)`
(`rpow_le_of_rpow_le_of_small`); combined with the projection-length bound
`1/δ_in' ≤ (c_in + 2)·(1/δ)^(2·e_in + 2)` (`section18InnerThreshold'_inv_le`) this yields
`δ_min,in ≤ δ_in' = section18InnerThreshold' input δ`. -/
theorem section18_innerThresholdAdmissible (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : (section18ComposedQuality input).deltaMin ≤ δ) :
    input.inner.quality.deltaMin ≤ section18InnerThreshold' input δ := by
  set cin := input.inner_list_polynomial.constant with hcin
  set ein := input.inner_list_polynomial.exponent with hein
  set c := lemma181ExplicitExponent input.toLemma181Input with hc
  set dmin := input.inner.quality.deltaMin with hdmin
  set B := dmin * (cin + 2) with hB
  have hdmin0 : 0 < dmin := input.inner.quality.deltaMin_pos
  have hcin_pos : 0 < cin := input.inner_list_polynomial.constant_pos
  have hein_nn : 0 ≤ ein := input.inner_list_polynomial.exponent_nonneg
  have hB0 : 0 < B := mul_pos hdmin0 (by linarith)
  have hsmall : B < 1 := input.inner_deltaMin_small
  -- leading component `(B)^c ≤ δ` from the composed `δ_min ≤ δ`
  have hcomp : Real.rpow B c ≤ δ := by
    have := lemma181CompositionDeltaMin_innerSmall_le input.toLemma181Input
      (c := c) (δ := δ) (by rw [hc]; exact h)
    exact this
  -- `c = 1/denom ≤ 1/(2·ein + 2)` since `denom ≥ 2·ein + 2`
  have hcle : c ≤ 1 / (2 * ein + 2) := by
    have hden : (2 * ein + 2 : ℝ) ≤ lemma181ExplicitExponentDenominator input.toLemma181Input := by
      have hOuter : 0 ≤ input.toLemma181Input.outer_list_polynomial.exponent :=
        input.toLemma181Input.outer_list_polynomial.exponent_nonneg
      have hpow1 : (1 : ℝ) ≤ ((2 ^ input.toLemma181Input.outer.params.depth : ℕ) : ℝ) := by
        have : (1 : ℕ) ≤ 2 ^ input.toLemma181Input.outer.params.depth := Nat.one_le_two_pow
        exact_mod_cast this
      have heq : (input.toLemma181Input.inner_list_polynomial.exponent : ℝ) = ein := by
        rw [hein]; rfl
      have hInner : 0 ≤ ein := hein_nn
      have htail : (16 + ein) ≤
          ((2 ^ input.toLemma181Input.outer.params.depth : ℕ) : ℝ) * (16 + ein) := by
        nlinarith [hInner]
      have hquad : 0 ≤ 2 * ein ^ 2 := by positivity
      have hlin4 : 0 ≤ 4 * ein := by linarith
      unfold lemma181ExplicitExponentDenominator
      rw [heq]
      nlinarith
    have hd : (0 : ℝ) < 2 * ein + 2 := by linarith
    rw [hc]
    unfold lemma181ExplicitExponent
    rw [div_le_div_iff₀ (lemma181ExplicitExponentDenominator_pos input.toLemma181Input) hd]
    linarith
  -- core: `B ≤ δ^(2·ein + 2)`
  have hBle : B ≤ Real.rpow δ (2 * ein + 2) :=
    rpow_le_of_rpow_le_of_small hB0 hsmall hein_nn hcle hcomp
  -- the projection-length bound, rewritten in `(l+1)/δ` and `1/δ` form
  have hinv : PCP.inverseErrorScale (section18InnerThreshold' input δ)
      ≤ (cin + 2) * Real.rpow (PCP.inverseErrorScale δ) (2 * ein + 2) := by
    rw [hcin, hein]; exact section18InnerThreshold'_inv_le input hδ0 hδ1
  set l : ℝ := (section18ProjLenBoundGlobal input δ : ℝ) with hl
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have hl1 : (0 : ℝ) < l + 1 := by linarith
  have hthr : section18InnerThreshold' input δ = δ / (l + 1) := rfl
  have hinvθ : PCP.inverseErrorScale (section18InnerThreshold' input δ) = (l + 1) / δ := by
    rw [hthr]; unfold PCP.inverseErrorScale; rw [one_div, inv_div]
  have hinvX : PCP.inverseErrorScale δ = 1 / δ := rfl
  rw [hinvθ, hinvX] at hinv
  rw [hthr, le_div_iff₀ hl1]
  -- `(l+1) ≤ δ · ((cin+2)·(1/δ)^(2ein+2))`
  have hlbound : (l + 1) ≤ δ * ((cin + 2) * Real.rpow (1 / δ) (2 * ein + 2)) := by
    have h2 := mul_le_mul_of_nonneg_left hinv (le_of_lt hδ0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hδ0)] at h2
  have hδ_inv0 : (0 : ℝ) ≤ 1 / δ := by positivity
  have hprod : Real.rpow δ (2 * ein + 2) * Real.rpow (1 / δ) (2 * ein + 2) = 1 := by
    have h2 := (Real.mul_rpow (le_of_lt hδ0) hδ_inv0 (z := 2 * ein + 2)).symm
    rw [show δ * (1 / δ) = 1 by rw [mul_one_div, div_self (ne_of_gt hδ0)], Real.one_rpow] at h2
    exact h2
  have hrp0 : (0 : ℝ) ≤ Real.rpow (1 / δ) (2 * ein + 2) :=
    le_of_lt (Real.rpow_pos_of_pos (by positivity) _)
  calc dmin * (l + 1)
      ≤ dmin * (δ * ((cin + 2) * Real.rpow (1 / δ) (2 * ein + 2))) :=
        mul_le_mul_of_nonneg_left hlbound (le_of_lt hdmin0)
    _ = δ * (B * Real.rpow (1 / δ) (2 * ein + 2)) := by rw [hB]; ring
    _ ≤ δ * (Real.rpow δ (2 * ein + 2) * Real.rpow (1 / δ) (2 * ein + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hδ0)
        exact mul_le_mul_of_nonneg_right hBle hrp0
    _ = δ * 1 := by rw [hprod]
    _ = δ := mul_one δ

/-- **The inner-list-length reabsorption bound at the inner threshold**:
`l_in(δ_in') + 1 ≤ K_out · X^((2e_in+2)·e_in)` with `K_out := c_in·(c_in+2)^{e_in} + 2`,
`X = 1/δ`.  Combines the ceiling bound `l_in(δ_in') ≤ inner.bound(δ_in')+1` with the
quadratic inner-factor bound `section18_innerBound_at_threshold'`
(`inner.bound(δ_in') ≤ c_in·(c_in+2)^{e_in}·X^((2e_in+2)·e_in)`) and `X ≥ 1`.  This is the
length factor by which `section18OuterThreshold = δ/(l_in(δ_in')+1)` divides `δ`; it makes the
outer-threshold admissibility's exponent quadratic in `e_in` (since `(2e_in+2)·e_in =
2e_in + 2e_in²`). -/
theorem section18_listLen_chain (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) + 1)
      ≤ (input.inner_list_polynomial.constant
            * Real.rpow (input.inner_list_polynomial.constant + 2)
                input.inner_list_polynomial.exponent + 2)
          * Real.rpow (PCP.inverseErrorScale δ)
              ((2 * input.inner_list_polynomial.exponent + 2)
                * input.inner_list_polynomial.exponent) := by
  set X : ℝ := PCP.inverseErrorScale δ with hXdef
  set cin := input.inner_list_polynomial.constant with hcin
  set ein := input.inner_list_polynomial.exponent with hein
  set din := section18InnerThreshold' input δ with hdin
  have hXpos : 0 < X := by rw [hXdef]; unfold PCP.inverseErrorScale; exact div_pos one_pos hδ0
  have hX1 : 1 ≤ X := by rw [hXdef]; unfold PCP.inverseErrorScale; rw [le_div_iff₀ hδ0]; linarith
  have hcin_pos : 0 < cin := input.inner_list_polynomial.constant_pos
  have hein_nn : 0 ≤ ein := input.inner_list_polynomial.exponent_nonneg
  have hdin0 : 0 < din := section18InnerThreshold'_pos input hδ0
  have hdin1 : din < 1 := section18InnerThreshold'_lt_one input hδ0 hδ1
  set A : ℝ := (2 * ein + 2) * ein with hA
  set Cb : ℝ := cin * Real.rpow (cin + 2) ein with hCb
  have hCb0 : 0 < Cb := by rw [hCb]; exact mul_pos hcin_pos (Real.rpow_pos_of_pos (by linarith) _)
  have hA_nn : 0 ≤ A := by rw [hA]; exact mul_nonneg (by linarith) hein_nn
  have hXA_ge1 : (1 : ℝ) ≤ Real.rpow X A := Real.one_le_rpow hX1 hA_nn
  have hbin : input.inner.quality.listMax.bound din ≤ Cb * Real.rpow X A := by
    have := section18_innerBound_at_threshold' input hδ0 hδ1
    rw [hCb, hA, hdin, hXdef, hcin, hein]; exact this
  have hbin_nn : 0 ≤ input.inner.quality.listMax.bound din :=
    le_of_lt (input.inner.quality.listMax.positive _ hdin0 hdin1)
  have hLcast : (section18InnerListLen input din : ℝ) ≤ input.inner.quality.listMax.bound din + 1 := by
    unfold section18InnerListLen
    exact le_of_lt (Nat.ceil_lt_add_one hbin_nn)
  have hgoal : (section18InnerListLen input din : ℝ) + 1 ≤ (Cb + 2) * Real.rpow X A := by
    have h1 : (section18InnerListLen input din : ℝ) + 1 ≤ Cb * Real.rpow X A + 2 := by linarith
    have h2 : Cb * Real.rpow X A + 2 ≤ Cb * Real.rpow X A + 2 * Real.rpow X A := by nlinarith [hXA_ge1]
    have h3 : Cb * Real.rpow X A + 2 * Real.rpow X A = (Cb + 2) * Real.rpow X A := by ring
    linarith [h3 ▸ h2]
  rw [hdin] at hgoal
  exact hgoal

/-- **Exponent-form absorption (`Kout` moves into the soundness constant).**
With `δ_out := δ^{(2e+2)·e + 1}` (`section18OuterThresholdExp`), the §18 `V`-side union
over `l_in` reabsorbs to `l_in · δ_out ≤ Kout · δ`, where `Kout = c·(c+2)^e + 2` is the
(fixed) inner list-product constant.  Compare `section18OuterThreshold_absorption`
(RHS `≤ δ`): here the list scale `Kout` multiplies the `δ` on the RHS, entering the
soundness constant, instead of being forced into `δ_out` (and hence into the field-size
floor).  Proof: the `section18_listLen_chain` bound `l_in + 1 ≤ Kout · (1/δ)^A`
(`A = (2e+2)·e`) times `δ^{A+1}` telescopes via `(1/δ)^A · δ^{A+1} = δ`. -/
theorem section18OuterThresholdExp_absorption (input : Section18CompositionInput) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
        * section18OuterThresholdExp input δ
      ≤ (input.inner_list_polynomial.constant
          * Real.rpow (input.inner_list_polynomial.constant + 2)
              input.inner_list_polynomial.exponent + 2) * δ := by
  unfold section18OuterThresholdExp
  set e := input.inner_list_polynomial.exponent with he
  set Kout : ℝ := input.inner_list_polynomial.constant
      * Real.rpow (input.inner_list_polynomial.constant + 2) e + 2 with hKout
  set A : ℝ := (2 * e + 2) * e with hA
  set l : ℝ := (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) with hl
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have hchain : l + 1 ≤ Kout * Real.rpow (PCP.inverseErrorScale δ) A := by
    rw [hl, hKout, hA, he]; exact section18_listLen_chain input hδ0 hδ1
  have hX : PCP.inverseErrorScale δ = 1 / δ := rfl
  rw [hX] at hchain
  have hpid : ((1 / δ) ^ A) * (δ ^ (A + 1)) = δ := by
    rw [one_div, Real.inv_rpow hδ0.le, Real.rpow_add hδ0, Real.rpow_one,
        inv_mul_cancel_left₀ (by positivity : (δ ^ A) ≠ 0)]
  have hδp_nn : (0 : ℝ) ≤ δ ^ (A + 1) := (Real.rpow_pos_of_pos hδ0 _).le
  calc l * (δ ^ (A + 1))
      ≤ (l + 1) * (δ ^ (A + 1)) := by nlinarith [hδp_nn]
    _ ≤ (Kout * ((1 / δ) ^ A)) * (δ ^ (A + 1)) := mul_le_mul_of_nonneg_right hchain hδp_nn
    _ = Kout * (((1 / δ) ^ A) * (δ ^ (A + 1))) := by ring
    _ = Kout * δ := by rw [hpid]

/-- From `x^c ≤ δ` and `p ≤ 1/c`, conclude `x ≤ δ^p`: raise to `1/c`
(`x = (x^c)^{1/c} ≤ δ^{1/c}`), then `δ^{1/c} ≤ δ^p` since `δ < 1` and `p ≤ 1/c`. -/
private theorem section18_exp_admiss_core {x δ c p : ℝ} (hx : 0 ≤ x) (hc : 0 < c)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp : p ≤ 1 / c) (hxc : x ^ c ≤ δ) : x ≤ δ ^ p := by
  have h1 : x ≤ δ ^ (1 / c) := by
    have hmono := Real.rpow_le_rpow (Real.rpow_nonneg hx c) hxc
      (le_of_lt (by positivity : (0 : ℝ) < 1 / c))
    rwa [← Real.rpow_mul hx, mul_one_div, div_self (ne_of_gt hc), Real.rpow_one] at hmono
  exact le_trans h1 (Real.rpow_le_rpow_of_exponent_ge hδ0 (le_of_lt hδ1) hp)

/-- **§18 exponent-form outer-threshold admissibility (paper Lemma 18.1, `δ_min,out^c`).**
The admissibility `δ_min,out ≤ δ_out = δ^{(2e+2)e+1}`, derived from only the
`δ_min,out^c` component of the composed `δ_min` (no list scale `Kout`).  With the division-form
threshold `δ/(l_in+1)` one would instead need the `Kout`-dependent component, forcing
`δ_min,out < 1/Kout` and hence a `Kout`-dependent lower bound on `|𝔽|`.  Here `Kout` never
touches `δ_min,out`; the exponent condition `(2e+2)e+1 ≤ 1/c` is the
`lemma181ExplicitExponentDenominator_quadratic` bound. -/
theorem section18_outerThresholdAdmissible_exp (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : (section18ComposedQuality input).deltaMin ≤ δ) :
    input.outer.quality.deltaMin ≤ section18OuterThresholdExp input δ := by
  set c := lemma181ExplicitExponent input.toLemma181Input with hc
  have hcpos : 0 < c := by
    rw [hc]; unfold lemma181ExplicitExponent
    exact div_pos one_pos (lemma181ExplicitExponentDenominator_pos input.toLemma181Input)
  have hcomp : lemma181CompositionDeltaMin input.toLemma181Input c ≤ δ := h
  have hclean : Real.rpow input.outer.quality.deltaMin c ≤ δ :=
    lemma181CompositionDeltaMin_outerClean_le input.toLemma181Input hcomp
  have hple :
      ((2 * input.inner_list_polynomial.exponent + 2)
          * input.inner_list_polynomial.exponent + 1) ≤ 1 / c := by
    rw [hc]; unfold lemma181ExplicitExponent; rw [one_div_one_div]
    have hquad := lemma181ExplicitExponentDenominator_quadratic input.toLemma181Input
    have hXe : input.toLemma181Input.inner_list_polynomial.exponent
        = input.inner_list_polynomial.exponent := rfl
    rw [hXe] at hquad
    nlinarith [hquad]
  unfold section18OuterThresholdExp
  exact section18_exp_admiss_core (le_of_lt input.outer.quality.deltaMin_pos) hcpos hδ0 hδ1
    hple hclean

/-- **Two-index exponent-form admissibility.**
`δ_min,out ≤ δ_out = δ^{A_T+1}` (`section18OuterThresholdWithTargetsExp`), from only the
`δ_min,out^c` component of the composed `δ_min` (no list scale).  Exponent condition
`A_T+1 ≤ 1/c = lemma181ExplicitExponentDenominator`, with margin
`14 + outer_exp + e + 16·2^{depth} ≥ 0`. -/
theorem section18_outerThresholdWithTargetsAdmissible_exp (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : (section18ComposedQuality input).deltaMin ≤ δ) :
    input.outer.quality.deltaMin ≤ section18OuterThresholdWithTargetsExp input δ := by
  set c := lemma181ExplicitExponent input.toLemma181Input with hc
  have hcpos : 0 < c := by
    rw [hc]; unfold lemma181ExplicitExponent
    exact div_pos one_pos (lemma181ExplicitExponentDenominator_pos input.toLemma181Input)
  have hcomp : lemma181CompositionDeltaMin input.toLemma181Input c ≤ δ := h
  have hclean : Real.rpow input.outer.quality.deltaMin c ≤ δ :=
    lemma181CompositionDeltaMin_outerClean_le input.toLemma181Input hcomp
  have hple :
      ((2 * input.inner_list_polynomial.exponent + 2) * input.inner_list_polynomial.exponent
          + (1 + 2 * input.inner_list_polynomial.exponent
              + (2 * input.inner_list_polynomial.exponent + 2)
                * ((2 ^ input.outer.params.depth : ℕ) : ℝ))) + 1 ≤ 1 / c := by
    rw [hc]; unfold lemma181ExplicitExponent; rw [one_div_one_div]
    unfold lemma181ExplicitExponentDenominator
    have hXe : input.toLemma181Input.inner_list_polynomial.exponent
        = input.inner_list_polynomial.exponent := rfl
    have hXoe : input.toLemma181Input.outer_list_polynomial.exponent
        = input.outer_list_polynomial.exponent := rfl
    have hXd : input.toLemma181Input.outer.params.depth = input.outer.params.depth := rfl
    rw [hXe, hXoe, hXd]
    have he : 0 ≤ input.inner_list_polynomial.exponent := input.inner_list_polynomial.exponent_nonneg
    have hoe : 0 ≤ input.outer_list_polynomial.exponent := input.outer_list_polynomial.exponent_nonneg
    have hd : 0 ≤ ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by positivity
    have hde : (0 : ℝ)
        ≤ ((2 ^ input.outer.params.depth : ℕ) : ℝ) * input.inner_list_polynomial.exponent :=
      mul_nonneg hd he
    nlinarith [he, hoe, hd, hde, sq_nonneg input.inner_list_polynomial.exponent]
  unfold section18OuterThresholdWithTargetsExp
  exact section18_exp_admiss_core (le_of_lt input.outer.quality.deltaMin_pos) hcpos hδ0 hδ1
    hple hclean

/-- **Exponent-form V-side outer-closure bound (paper Lemma 18.1 + Prop 18.2).**
Identical to `section18_VBound` but with the exponent-form threshold
`section18OuterThresholdExp` (`δ_out = δ^{(2e+2)e+1}`).  The list-scale constant
`Kout = c·(c+2)^e + 2` multiplies the `δ` in the conclusion, so it enters the
soundness constant (`outerSC · Kout · δ = O(δ)`), not `δ_out` (hence not the field size).
The per-`i0` outer closure (`section18_perI0OuterClosure_le'`, which is
threshold-parametric) gives `≤ outerSC · δ_out`, and `section18OuterThresholdExp_absorption`
(`l_in · δ_out ≤ Kout · δ`) reabsorbs the union to `outerSC · Kout · δ`. -/
theorem section18_VBound_exp (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hθ1 : section18OuterThresholdExp input δ < 1)
    (hθout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin
        ≤ section18OuterThresholdExp input δ)
    (CAoutOf : ℕ → ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded)) :
    @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
        (section18ComposedGraph input geom tupleD).fintypeEdge
      (fun e => ∃ i0 ∈ List.range (section18InnerListLen input (section18InnerThreshold' input δ)),
        (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
            (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1 ∧
          ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                      (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) hθout hθ1).choose →
            ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1 f)
      ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
          * ((input.inner_list_polynomial.constant
              * Real.rpow (input.inner_list_polynomial.constant + 2)
                  input.inner_list_polynomial.exponent + 2) * δ) := by
  classical
  let := (section18ComposedGraph input geom tupleD).fintypeEdge
  have hSC0 : (0 : ℝ) ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant :=
    le_of_lt (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant_pos
  have habs : (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
      * section18OuterThresholdExp input δ
      ≤ (input.inner_list_polynomial.constant
          * Real.rpow (input.inner_list_polynomial.constant + 2)
              input.inner_list_polynomial.exponent + 2) * δ :=
    section18OuterThresholdExp_absorption input hδ0 hδ1
  have hpred :
      (fun e : (section18ComposedGraph input geom tupleD).Edge =>
        ∃ i0 ∈ List.range (section18InnerListLen input (section18InnerThreshold' input δ)),
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) hθout hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf i0) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0) e.1 f)
        = (fun e : (section18ComposedGraph input geom tupleD).Edge =>
            ∃ i0 : Fin (section18InnerListLen input (section18InnerThreshold' input δ)),
              (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
                  (CAoutOf i0.val) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0.val) e.1 ∧
                ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                            (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0.val) hθout hθ1).choose →
                  ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                      (CAoutOf i0.val) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0.val) e.1 f) := by
    funext e; apply propext; constructor
    · rintro ⟨i0, hi0, hPi⟩; exact ⟨⟨i0, List.mem_range.mp hi0⟩, hPi⟩
    · rintro ⟨⟨i0, hi0⟩, hPi⟩; exact ⟨i0, List.mem_range.mpr hi0, hPi⟩
  rw [hpred]
  refine le_trans (Probability.eventProb_exists_le_sum
    (ι := Fin (section18InnerListLen input (section18InnerThreshold' input δ)))
    (E := fun i0 (e : (section18ComposedGraph input geom tupleD).Edge) =>
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
          (CAoutOf i0.val) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0.val) e.1 ∧
        ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                    (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0.val) hθout hθ1).choose →
          ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
              (CAoutOf i0.val) (section18CBoutAt input geom tupleD dflt CB (δ := section18InnerThreshold' input δ) i0.val) e.1 f)) ?_
  refine le_trans (Finset.sum_le_card_nsmul Finset.univ _
    ((input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
      * section18OuterThresholdExp input δ)
    (fun i0 _ => section18_perI0OuterClosure_le' input geom tupleD dflt CB hθ1 hθout i0.val
      (CAoutOf i0.val))) ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  calc (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) *
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
            * section18OuterThresholdExp input δ)
      = (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
          * ((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
              * section18OuterThresholdExp input δ) := by ring
    _ ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
          * ((input.inner_list_polynomial.constant
              * Real.rpow (input.inner_list_polynomial.constant + 2)
                  input.inner_list_polynomial.exponent + 2) * δ) :=
        mul_le_mul_of_nonneg_left habs hSC0

/-- **Target-list length reabsorption** for Proposition 18.4:
`l_in^* + 1` is polynomial in `1/δ`.  This bounds
`ceil(l'_in * 2 / δ_T^(2^depth))`, using the
`l'_in` and `1/δ_T` estimates above. -/
theorem section18_targetOuterListLen_chain (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((section18TargetOuterListLen input δ : ℝ) + 1)
      ≤ (2 * (input.inner_list_polynomial.constant + 2)
            * Real.rpow (input.inner_list_polynomial.constant + 2)
                ((2 ^ input.outer.params.depth : ℕ) : ℝ) + 2)
          * Real.rpow (PCP.inverseErrorScale δ)
              (1 + 2 * input.inner_list_polynomial.exponent
                + (2 * input.inner_list_polynomial.exponent + 2)
                  * ((2 ^ input.outer.params.depth : ℕ) : ℝ)) := by
  set X : ℝ := PCP.inverseErrorScale δ with hXdef
  set cin := input.inner_list_polynomial.constant with hcin
  set ein := input.inner_list_polynomial.exponent with hein
  set n : ℕ := 2 ^ input.outer.params.depth with hn
  set D : ℝ := (n : ℝ) with hD
  set din : ℝ := section18InnerThreshold' input δ with hdin
  set B : ℝ := 1 + 2 * ein + (2 * ein + 2) * D with hB
  set K : ℝ := 2 * (cin + 2) * Real.rpow (cin + 2) D with hK
  have hXpos : 0 < X := by
    rw [hXdef]; unfold PCP.inverseErrorScale
    exact div_pos one_pos hδ0
  have hX1 : 1 ≤ X := by
    rw [hXdef]; unfold PCP.inverseErrorScale
    rw [le_div_iff₀ hδ0]; linarith
  have hcin_pos : 0 < cin := input.inner_list_polynomial.constant_pos
  have hein_nn : 0 ≤ ein := input.inner_list_polynomial.exponent_nonneg
  have hD_nn : 0 ≤ D := by rw [hD]; positivity
  have hB_nn : 0 ≤ B := by rw [hB]; nlinarith [hein_nn, hD_nn]
  have hXB_ge1 : (1 : ℝ) ≤ Real.rpow X B := Real.one_le_rpow hX1 hB_nn
  have hdin0 : 0 < din := by rw [hdin]; exact section18InnerThreshold'_pos input hδ0
  have hdin1 : din < 1 := by rw [hdin]; exact section18InnerThreshold'_lt_one input hδ0 hδ1
  have hglob : (section18ProjLenBoundGlobal input δ : ℝ)
      ≤ (cin + 2) * Real.rpow X (1 + 2 * ein) := by
    set lglob : ℝ := (section18ProjLenBoundGlobal input δ : ℝ) with hlglob
    have hinvθ : PCP.inverseErrorScale (section18InnerThreshold' input δ)
        = (lglob + 1) * X := by
      unfold PCP.inverseErrorScale section18InnerThreshold'
      rw [hXdef, hlglob]
      unfold PCP.inverseErrorScale
      field_simp
    have hinvθ_le : PCP.inverseErrorScale (section18InnerThreshold' input δ)
        ≤ (cin + 2) * Real.rpow X (2 * ein + 2) := by
      rw [hXdef, hcin, hein]
      exact section18InnerThreshold'_inv_le input hδ0 hδ1
    rw [hinvθ] at hinvθ_le
    have hXr : Real.rpow X (2 * ein + 2) = Real.rpow X (2 * ein + 1) * X := by
      have hadd := Real.rpow_add hXpos (2 * ein + 1) 1
      rw [Real.rpow_one] at hadd
      rw [show (2 : ℝ) * ein + 2 = (2 * ein + 1) + 1 by ring]
      exact hadd
    rw [hXr] at hinvθ_le
    have hcancel : lglob + 1 ≤ (cin + 2) * Real.rpow X (2 * ein + 1) := by
      have h2 : (lglob + 1) * X ≤ ((cin + 2) * Real.rpow X (2 * ein + 1)) * X := by
        calc (lglob + 1) * X ≤ (cin + 2) * (Real.rpow X (2 * ein + 1) * X) := hinvθ_le
          _ = ((cin + 2) * Real.rpow X (2 * ein + 1)) * X := by ring
      exact le_of_mul_le_mul_right h2 hXpos
    have hexp : (2 : ℝ) * ein + 1 = 1 + 2 * ein := by ring
    rw [hexp] at hcancel
    linarith
  have hinv : PCP.inverseErrorScale din
      ≤ (cin + 2) * Real.rpow X (2 * ein + 2) := by
    rw [hdin, hXdef, hcin, hein]
    exact section18InnerThreshold'_inv_le input hδ0 hδ1
  have hinv_pos : 0 < PCP.inverseErrorScale din := by
    unfold PCP.inverseErrorScale
    exact div_pos one_pos hdin0
  have hpow_mono :
      Real.rpow (PCP.inverseErrorScale din) D
        ≤ Real.rpow ((cin + 2) * Real.rpow X (2 * ein + 2)) D :=
    Real.rpow_le_rpow (le_of_lt hinv_pos) hinv hD_nn
  have hsplit : Real.rpow ((cin + 2) * Real.rpow X (2 * ein + 2)) D
      = Real.rpow (cin + 2) D * Real.rpow X ((2 * ein + 2) * D) := by
    have hmul : Real.rpow ((cin + 2) * Real.rpow X (2 * ein + 2)) D
        = Real.rpow (cin + 2) D * Real.rpow (Real.rpow X (2 * ein + 2)) D :=
      Real.mul_rpow (by linarith) (le_of_lt (Real.rpow_pos_of_pos hXpos _))
    have hrpow : Real.rpow (Real.rpow X (2 * ein + 2)) D
        = Real.rpow X ((2 * ein + 2) * D) :=
      (Real.rpow_mul (le_of_lt hXpos) (2 * ein + 2) D).symm
    rw [hmul, hrpow]
  have hdiv_eq :
      2 / din ^ n = 2 * Real.rpow (PCP.inverseErrorScale din) D := by
    have hrpowNat : Real.rpow (PCP.inverseErrorScale din) D
        = (PCP.inverseErrorScale din) ^ n := by
      rw [hD]
      exact Real.rpow_natCast (PCP.inverseErrorScale din) n
    rw [hrpowNat]
    unfold PCP.inverseErrorScale
    rw [one_div_pow, div_eq_mul_one_div]
  have hterm : 2 / din ^ n
      ≤ 2 * Real.rpow (cin + 2) D * Real.rpow X ((2 * ein + 2) * D) := by
    rw [hdiv_eq]
    calc 2 * Real.rpow (PCP.inverseErrorScale din) D
        ≤ 2 * Real.rpow ((cin + 2) * Real.rpow X (2 * ein + 2)) D :=
          mul_le_mul_of_nonneg_left hpow_mono (by norm_num)
      _ = 2 * (Real.rpow (cin + 2) D * Real.rpow X ((2 * ein + 2) * D)) := by rw [hsplit]
      _ = 2 * Real.rpow (cin + 2) D * Real.rpow X ((2 * ein + 2) * D) := by ring
  have hterm_nonneg : 0 ≤ 2 / din ^ n := by positivity
  have hright_nonneg :
      0 ≤ (cin + 2) * Real.rpow X (1 + 2 * ein) := by
    exact mul_nonneg (by linarith) (le_of_lt (Real.rpow_pos_of_pos hXpos _))
  have hprod : (section18ProjLenBoundGlobal input δ : ℝ) * (2 / din ^ n)
      ≤ K * Real.rpow X B := by
    have hraw : (section18ProjLenBoundGlobal input δ : ℝ) * (2 / din ^ n)
        ≤ ((cin + 2) * Real.rpow X (1 + 2 * ein))
            * (2 * Real.rpow (cin + 2) D * Real.rpow X ((2 * ein + 2) * D)) :=
      mul_le_mul hglob hterm hterm_nonneg hright_nonneg
    have hXcombine : Real.rpow X (1 + 2 * ein)
        * Real.rpow X ((2 * ein + 2) * D) = Real.rpow X B := by
      rw [hB]
      exact (Real.rpow_add hXpos (1 + 2 * ein) ((2 * ein + 2) * D)).symm
    have hrw : ((cin + 2) * Real.rpow X (1 + 2 * ein))
            * (2 * Real.rpow (cin + 2) D * Real.rpow X ((2 * ein + 2) * D))
        = K * (Real.rpow X (1 + 2 * ein)
            * Real.rpow X ((2 * ein + 2) * D)) := by
      rw [hK]; ring
    rwa [hrw, hXcombine] at hraw
  have hceil : (section18TargetOuterListLen input δ : ℝ)
      ≤ (section18ProjLenBoundGlobal input δ : ℝ) * (2 / din ^ n) + 1 := by
    unfold section18TargetOuterListLen
    rw [← hdin, ← hn]
    exact le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _)
      (by positivity : 0 ≤ 2 / din ^ n)))
  have hgoal : (section18TargetOuterListLen input δ : ℝ) + 1
      ≤ (K + 2) * Real.rpow X B := by
    have h1 : (section18TargetOuterListLen input δ : ℝ) + 1
        ≤ (section18ProjLenBoundGlobal input δ : ℝ) * (2 / din ^ n) + 2 := by
      linarith
    have h2 : (section18ProjLenBoundGlobal input δ : ℝ) * (2 / din ^ n) + 2
        ≤ K * Real.rpow X B + 2 := by
      linarith
    have h3 : K * Real.rpow X B + 2
        ≤ K * Real.rpow X B + 2 * Real.rpow X B := by
      nlinarith [hXB_ge1]
    have h4 : K * Real.rpow X B + 2 * Real.rpow X B
        = (K + 2) * Real.rpow X B := by ring
    linarith [h4 ▸ h3]
  rw [hK, hB, hXdef, hcin, hein, hD, hn] at hgoal
  exact hgoal

/-- Denominator reabsorption for the two-index threshold with the target factor:
`l_in·l_in^*+1 ≤ K_target · X^P`. -/
theorem section18_outerThresholdWithTargets_denominator_chain
    (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
        * (section18TargetOuterListLen input δ : ℝ) + 1)
      ≤ lemma181TargetThresholdScale input.toLemma181Input
          * Real.rpow (PCP.inverseErrorScale δ)
              (((2 * input.inner_list_polynomial.exponent + 2)
                  * input.inner_list_polynomial.exponent)
                + (1 + 2 * input.inner_list_polynomial.exponent
                    + (2 * input.inner_list_polynomial.exponent + 2)
                      * ((2 ^ input.outer.params.depth : ℕ) : ℝ))) := by
  set X : ℝ := PCP.inverseErrorScale δ with hXdef
  set cin := input.inner_list_polynomial.constant with hcin
  set ein := input.inner_list_polynomial.exponent with hein
  set D : ℝ := ((2 ^ input.outer.params.depth : ℕ) : ℝ) with hD
  set A : ℝ := (2 * ein + 2) * ein with hA
  set B : ℝ := 1 + 2 * ein + (2 * ein + 2) * D with hB
  set P : ℝ := A + B with hP
  set Kout : ℝ := cin * Real.rpow (cin + 2) ein + 2 with hKout
  set Ktar : ℝ := 2 * (cin + 2) * Real.rpow (cin + 2) D + 2 with hKtar
  have hXpos : 0 < X := by
    rw [hXdef]; unfold PCP.inverseErrorScale
    exact div_pos one_pos hδ0
  have hX1 : 1 ≤ X := by
    rw [hXdef]; unfold PCP.inverseErrorScale
    rw [le_div_iff₀ hδ0]; linarith
  have hcin_pos : 0 < cin := input.inner_list_polynomial.constant_pos
  have hein_nn : 0 ≤ ein := input.inner_list_polynomial.exponent_nonneg
  have hD_nn : 0 ≤ D := by rw [hD]; positivity
  have hA_nn : 0 ≤ A := by rw [hA]; nlinarith [hein_nn]
  have hB_nn : 0 ≤ B := by rw [hB]; nlinarith [hein_nn, hD_nn]
  have hP_nn : 0 ≤ P := by rw [hP]; nlinarith [hA_nn, hB_nn]
  have hXP_ge1 : (1 : ℝ) ≤ Real.rpow X P := Real.one_le_rpow hX1 hP_nn
  have hKout_pos : 0 < Kout := by
    rw [hKout]
    have hpow : 0 < Real.rpow (cin + 2) ein :=
      Real.rpow_pos_of_pos (by linarith) _
    nlinarith [hcin_pos, hpow]
  have hKtar_pos : 0 < Ktar := by
    rw [hKtar]
    have hpow : 0 < Real.rpow (cin + 2) D :=
      Real.rpow_pos_of_pos (by linarith) _
    nlinarith [hcin_pos, hpow]
  have hL : (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
      ≤ Kout * Real.rpow X A := by
    have h := section18_listLen_chain input hδ0 hδ1
    rw [← hXdef, ← hcin, ← hein, ← hA, ← hKout] at h
    linarith
  have hJ : (section18TargetOuterListLen input δ : ℝ)
      ≤ Ktar * Real.rpow X B := by
    have h := section18_targetOuterListLen_chain input hδ0 hδ1
    rw [← hXdef, ← hcin, ← hein, ← hD, ← hB, ← hKtar] at h
    linarith
  have hprod : (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
        * (section18TargetOuterListLen input δ : ℝ)
      ≤ (Kout * Ktar) * Real.rpow X P := by
    have hraw :
        (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
          * (section18TargetOuterListLen input δ : ℝ)
        ≤ (Kout * Real.rpow X A) * (Ktar * Real.rpow X B) := by
      apply mul_le_mul hL hJ
      · exact Nat.cast_nonneg _
      · exact mul_nonneg (le_of_lt hKout_pos) (le_of_lt (Real.rpow_pos_of_pos hXpos A))
    have hXcombine : Real.rpow X A * Real.rpow X B = Real.rpow X P := by
      rw [hP]
      exact (Real.rpow_add hXpos A B).symm
    have hrw : (Kout * Real.rpow X A) * (Ktar * Real.rpow X B)
        = (Kout * Ktar) * (Real.rpow X A * Real.rpow X B) := by ring
    rwa [hrw, hXcombine] at hraw
  have hgoal :
      (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
          * (section18TargetOuterListLen input δ : ℝ) + 1
        ≤ ((Kout * Ktar) + 1) * Real.rpow X P := by
    have h1 :
        (section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
            * (section18TargetOuterListLen input δ : ℝ) + 1
          ≤ (Kout * Ktar) * Real.rpow X P + 1 := by
      linarith
    have h2 : (Kout * Ktar) * Real.rpow X P + 1
        ≤ (Kout * Ktar) * Real.rpow X P + 1 * Real.rpow X P := by
      nlinarith [hXP_ge1]
    have h3 : (Kout * Ktar) * Real.rpow X P + 1 * Real.rpow X P
        = ((Kout * Ktar) + 1) * Real.rpow X P := by ring
    linarith [h3 ▸ h2]
  rw [hKout, hKtar, hP, hA, hB, hcin, hein, hD] at hgoal
  simpa [lemma181TargetThresholdScale, Section18CompositionInput.toLemma181Input,
    hXdef, hP, hA, hB, hein, hD] using hgoal

/-- Reusable exponent-form telescoping (abstract `A`, so `Real.rpow_add` targets `δ^(A+1)`
unambiguously): from the list-product chain `l + 1 ≤ Kt·(1/δ)^A`, conclude
`l · δ^{A+1} ≤ Kt · δ` — the list scale `Kt` lands in the constant. -/
private theorem section18_exp_telescope {δ l Kt A : ℝ} (hδ0 : 0 < δ)
    (hchain : l + 1 ≤ Kt * ((1 / δ) ^ A)) :
    l * (δ ^ (A + 1)) ≤ Kt * δ := by
  have hpid : ((1 / δ) ^ A) * (δ ^ (A + 1)) = δ := by
    rw [one_div, Real.inv_rpow hδ0.le, Real.rpow_add hδ0, Real.rpow_one,
        inv_mul_cancel_left₀ (by positivity : (δ ^ A) ≠ 0)]
  have hδp_nn : (0 : ℝ) ≤ δ ^ (A + 1) := (Real.rpow_pos_of_pos hδ0 _).le
  calc l * (δ ^ (A + 1))
      ≤ (l + 1) * (δ ^ (A + 1)) := by nlinarith [hδp_nn]
    _ ≤ (Kt * ((1 / δ) ^ A)) * (δ ^ (A + 1)) := mul_le_mul_of_nonneg_right hchain hδp_nn
    _ = Kt * (((1 / δ) ^ A) * (δ ^ (A + 1))) := by ring
    _ = Kt * δ := by rw [hpid]

/-- **Exponent-form two-index absorption (`Ktarget` moves into the soundness constant).**
`(l_in · l_in*) · δ_out ≤ Ktarget · δ` with `δ_out = δ^{A_T+1}`
(`section18OuterThresholdWithTargetsExp`).  Via the denominator chain
`l_in·l_in* + 1 ≤ Ktarget·(1/δ)^{A_T}` times `δ^{A_T+1}`, telescoping `(1/δ)^{A_T}·δ^{A_T+1} = δ`.
The list-product scale `Ktarget = lemma181TargetThresholdScale` thus enters the soundness
constant rather than the field-size floor. -/
theorem section18OuterThresholdWithTargetsExp_absorption
    (input : Section18CompositionInput) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
        * (section18TargetOuterListLen input δ : ℝ))
        * section18OuterThresholdWithTargetsExp input δ
      ≤ lemma181TargetThresholdScale input.toLemma181Input * δ := by
  unfold section18OuterThresholdWithTargetsExp
  set A : ℝ := (2 * input.inner_list_polynomial.exponent + 2)
        * input.inner_list_polynomial.exponent
        + (1 + 2 * input.inner_list_polynomial.exponent
            + (2 * input.inner_list_polynomial.exponent + 2)
              * ((2 ^ input.outer.params.depth : ℕ) : ℝ)) with hA
  have hchain : ((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ)
        * (section18TargetOuterListLen input δ : ℝ)) + 1
      ≤ lemma181TargetThresholdScale input.toLemma181Input
          * Real.rpow (PCP.inverseErrorScale δ) A := by
    rw [hA]; exact section18_outerThresholdWithTargets_denominator_chain input hδ0 hδ1
  have hX : PCP.inverseErrorScale δ = 1 / δ := rfl
  rw [hX] at hchain
  exact section18_exp_telescope hδ0 hchain

/-- **Exponent-form two-index V-side bound.**  The analogue of
`section18_VBound_twoIndex` with the exponent-form threshold
`section18OuterThresholdWithTargetsExp`.  The target list-product scale
`Ktarget = lemma181TargetThresholdScale` enters the soundness constant
(`≤ outerSC · Ktarget · δ = O(δ)`), not `δ_out` or the field size.  Uses the
threshold-parametric `section18_perI0OuterClosure_le'` and `…WithTargetsExp_absorption`. -/
theorem section18_VBound_twoIndex_exp
    (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hθ1 : section18OuterThresholdWithTargetsExp input δ < 1)
    (hθout : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin
        ≤ section18OuterThresholdWithTargetsExp input δ)
    (CAoutOf : ℕ → ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded)) :
    @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
        (section18ComposedGraph input geom tupleD).fintypeEdge
      (fun e =>
        ∃ i0 ∈ List.range (section18InnerListLen input (section18InnerThreshold' input δ)),
          ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
            (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
                (CAoutOf j0)
                (section18CBoutAt input geom tupleD dflt CB
                  (δ := section18InnerThreshold' input δ) i0) e.1 ∧
              ∀ f, f ∈ (section18_outerSoundnessStep input
                          (geom.outerTuple input tupleD)
                          (section18CBoutAt input geom tupleD dflt CB
                            (δ := section18InnerThreshold' input δ) i0)
                          hθout hθ1).choose →
                ¬ (input.outer.instanceOf
                    (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                    (CAoutOf j0)
                    (section18CBoutAt input geom tupleD dflt CB
                      (δ := section18InnerThreshold' input δ) i0) e.1 f)
      ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
          * (lemma181TargetThresholdScale input.toLemma181Input * δ) := by
  classical
  let := (section18ComposedGraph input geom tupleD).fintypeEdge
  set L : ℕ := section18InnerListLen input (section18InnerThreshold' input δ) with hL
  set J : ℕ := section18TargetOuterListLen input δ with hJ
  set θ : ℝ := section18OuterThresholdWithTargetsExp input δ with hθ
  have hSC0 : (0 : ℝ) ≤
      (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant :=
    le_of_lt (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant_pos
  have habs : ((L : ℝ) * (J : ℝ)) * θ ≤ lemma181TargetThresholdScale input.toLemma181Input * δ := by
    rw [hL, hJ, hθ]
    exact section18OuterThresholdWithTargetsExp_absorption input hδ0 hδ1
  have hpred :
      (fun e : (section18ComposedGraph input geom tupleD).Edge =>
        ∃ i0 ∈ List.range L, ∃ j0 ∈ List.range J,
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf j0)
              (section18CBoutAt input geom tupleD dflt CB
                (δ := section18InnerThreshold' input δ) i0) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input
                        (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB
                          (δ := section18InnerThreshold' input δ) i0)
                        hθout hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf j0)
                  (section18CBoutAt input geom tupleD dflt CB
                    (δ := section18InnerThreshold' input δ) i0) e.1 f)
        =
      (fun e : (section18ComposedGraph input geom tupleD).Edge =>
        ∃ ij : Fin L × Fin J,
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf ij.2.val)
              (section18CBoutAt input geom tupleD dflt CB
                (δ := section18InnerThreshold' input δ) ij.1.val) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input
                        (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB
                          (δ := section18InnerThreshold' input δ) ij.1.val)
                        hθout hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf ij.2.val)
                  (section18CBoutAt input geom tupleD dflt CB
                    (δ := section18InnerThreshold' input δ) ij.1.val) e.1 f) := by
    funext e
    apply propext
    constructor
    · rintro ⟨i0, hi0, j0, hj0, hP⟩
      exact ⟨(⟨i0, List.mem_range.mp hi0⟩, ⟨j0, List.mem_range.mp hj0⟩), hP⟩
    · rintro ⟨ij, hP⟩
      exact
        ⟨ij.1.val, List.mem_range.mpr ij.1.isLt,
          ij.2.val, List.mem_range.mpr ij.2.isLt, hP⟩
  change
    @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
        (section18ComposedGraph input geom tupleD).fintypeEdge
      (fun e =>
        ∃ i0 ∈ List.range L, ∃ j0 ∈ List.range J,
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf j0)
              (section18CBoutAt input geom tupleD dflt CB
                (δ := section18InnerThreshold' input δ) i0) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input
                        (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB
                          (δ := section18InnerThreshold' input δ) i0)
                        hθout hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf j0)
                  (section18CBoutAt input geom tupleD dflt CB
                    (δ := section18InnerThreshold' input δ) i0) e.1 f)
      ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
          * (lemma181TargetThresholdScale input.toLemma181Input * δ)
  rw [hpred]
  refine le_trans (Probability.eventProb_exists_le_sum
    (ι := Fin L × Fin J)
    (E := fun ij (e : (section18ComposedGraph input geom tupleD).Edge) =>
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
          (CAoutOf ij.2.val)
          (section18CBoutAt input geom tupleD dflt CB
            (δ := section18InnerThreshold' input δ) ij.1.val) e.1 ∧
        ∀ f, f ∈ (section18_outerSoundnessStep input
                    (geom.outerTuple input tupleD)
                    (section18CBoutAt input geom tupleD dflt CB
                      (δ := section18InnerThreshold' input δ) ij.1.val)
                    hθout hθ1).choose →
          ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
              (CAoutOf ij.2.val)
              (section18CBoutAt input geom tupleD dflt CB
                (δ := section18InnerThreshold' input δ) ij.1.val) e.1 f)) ?_
  refine le_trans (Finset.sum_le_card_nsmul Finset.univ _
    ((input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * θ)
    (fun ij _ =>
      section18_perI0OuterClosure_le' input geom tupleD dflt CB
        (δ := section18InnerThreshold' input δ) (θ := θ)
        (by rw [hθ]; exact hθ1)
        (by rw [hθ]; exact hθout)
        ij.1.val (CAoutOf ij.2.val))) ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul]
  calc ((L : ℝ) * (J : ℝ)) *
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant * θ)
      = (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant *
          (((L : ℝ) * (J : ℝ)) * θ) := by ring
    _ ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
          * (lemma181TargetThresholdScale input.toLemma181Input * δ) :=
        mul_le_mul_of_nonneg_left habs hSC0

/-- **§18 two-index soundness core with the exponent-form threshold.**
The analogue of `section18_soundnessCoreWithTargets` using `section18OuterThresholdWithTargetsExp`
(`δ_out = δ^{A_T+1}`).  The list-product scale `Ktarget = lemma181TargetThresholdScale`
enters the soundness constant (`… + outerSC·Ktarget`), not the field size, so the §16/§18
absorption imposes no `Ktarget`-dependent lower bound on `|𝔽|` (as needed in the
low-degree-test regime `m·d ≥ |𝔽|^{1−o(1)}`).  Admissibility is derived internally from the
`δ_min,out^c` component of the composed `δ_min` (no `hAdm` input needed); the V-side uses
`section18_VBound_twoIndex_exp`.  The composed list bound `(l_in+1)·l_out(δ^{A_T+1})` is still
`poly(1/δ)` (with a larger exponent). -/
theorem section18_soundnessCoreWithTargets_exp
    (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (dflt : input.inner.sourceDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδin' : input.inner.quality.deltaMin ≤ section18InnerThreshold' input δ)
    (HRI : ∀ CA, Section18MessageReadIdentity input geom tupleD CA CB)
    (Houter : Section18OuterTargetSatWithUnexplained input geom tupleD CB hδ hδ1
      (δin := section18InnerThreshold' input δ))
    (hAbs : ∀ CA, Section18OuterAbsorptionBundle' input geom tupleD CA CB hδ hδ1
      (δin := section18InnerThreshold' input δ)) :
    ∃ messages : List geom.composedDomain.Decoded,
      (messages.length : ℝ) ≤
          (input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1)
            * input.outer.quality.listMax.bound (section18OuterThresholdWithTargetsExp input δ) ∧
        ∀ CA : (section18ComposedGraph input geom tupleD).A →
            (section18ComposedSigmaA input).Decoded,
          @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
              (section18ComposedGraph input geom tupleD).fintypeEdge
            (fun e => (section18ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e ∧
              ∀ f, f ∈ messages → ¬ ∀ j : Fin input.outer.tupleArity,
                section18ComposedEval input geom tupleD e
                    (CA ((section18ComposedGraph input geom tupleD).left e)) j
                  = f.1 (tupleD (section18ComposedTupleIndex input geom tupleD e) j))
            ≤ ((((2 * geom.innerSoundnessConstant + 2) + 1) +
                (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
                  * lemma181TargetThresholdScale input.toLemma181Input)) * δ := by
  classical
  have hδpos : 0 < δ := lt_of_lt_of_le (section18ComposedQuality input).deltaMin_pos hδ
  have hθ1 : section18OuterThresholdWithTargetsExp input δ < 1 :=
    section18OuterThresholdWithTargetsExp_lt_one input hδpos hδ1
  have hAdm : (input.outer.instanceOf (geom.outerTuple input tupleD)).quality.deltaMin
      ≤ section18OuterThresholdWithTargetsExp input δ := by
    rw [input.outer.output_quality_eq (geom.outerTuple input tupleD)]
    exact section18_outerThresholdWithTargetsAdmissible_exp input hδpos hδ1 hδ
  have hSC0 : (0 : ℝ) ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
  refine ⟨section18ComposedMessagesWithTargets input geom tupleD dflt CB δ hAdm hθ1,
    section18ComposedMessagesWithTargets_length_le input geom tupleD dflt CB hAdm
      (section18OuterThresholdWithTargetsExp_pos input hδpos) hθ1 hδpos hδ1, ?_⟩
  intro CA
  obtain ⟨CAoutOf, targetUnexplained, hTargetProb, HTarget⟩ := Houter CA dflt
  have hcover := section18_cover_twoIndex input geom tupleD dflt CA CB hδ hδ1
    hAdm hθ1 hδin' (HRI CA) (section18_satBridge input geom tupleD CA CB)
    CAoutOf targetUnexplained HTarget
  refine le_trans (Probability.eventProb_mono hcover) ?_
  refine le_trans (Probability.eventProb_or_le _ _) ?_
  have hU :
      @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
          (section18ComposedGraph input geom tupleD).fintypeEdge
        (fun e =>
          ((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
              (section18InducedInnerCA input geom tupleD e.1 CA)
              (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
            ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
              ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
                  (section18InducedInnerCA input geom tupleD e.1 CA)
                  (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f)
          ∨ section18BAD2' input geom tupleD CA CB hδ hδ1 (section18InnerThreshold' input δ) e)
        ≤ ((geom.innerSoundnessConstant + 1) + (1 + geom.innerSoundnessConstant)) * δ := by
    have habs1 := hAbs CA
    refine section18_UBound input geom tupleD CA CB hδ hδ1
      (1 + geom.innerSoundnessConstant) (by linarith)
      (fun e => section18BAD2' input geom tupleD CA CB hδ hδ1
        (section18InnerThreshold' input δ) e) ?_
    intro e_out
    have habs2 :
        ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
            (geom.innerSoundnessConstant * section18InnerThreshold' input δ)
          ≤ geom.innerSoundnessConstant * δ := by
      have hLN : ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ)
          ≤ (section18ProjLenBoundGlobal input δ : ℝ) :=
        section18ProjList_len_le_global input geom tupleD CA CB hδ hδ1 e_out
      have hin'0 : 0 < section18InnerThreshold' input δ :=
        section18InnerThreshold'_pos input hδpos
      have hgabs : (section18ProjLenBoundGlobal input δ : ℝ) *
          section18InnerThreshold' input δ ≤ δ :=
        section18InnerThreshold'_absorption input hδpos
      calc ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) *
              (geom.innerSoundnessConstant * section18InnerThreshold' input δ)
          = geom.innerSoundnessConstant *
              (((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ)
                * section18InnerThreshold' input δ) := by ring
        _ ≤ geom.innerSoundnessConstant *
              ((section18ProjLenBoundGlobal input δ : ℝ) * section18InnerThreshold' input δ) := by
              apply mul_le_mul_of_nonneg_left _ hSC0
              exact mul_le_mul_of_nonneg_right hLN (le_of_lt hin'0)
        _ ≤ geom.innerSoundnessConstant * δ := mul_le_mul_of_nonneg_left hgabs hSC0
    exact section18_hEB' input geom tupleD CA CB hδ hδ1 hδin'
      (section18InnerThreshold'_lt_one input hδpos hδ1) e_out (habs1 e_out) habs2
  have hA :
      @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
          (section18ComposedGraph input geom tupleD).fintypeEdge
        (fun e =>
          (((section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
              (section18InducedInnerCA input geom tupleD e.1 CA)
              (section18InducedInnerCB input geom tupleD e.1 CB) e.2 ∧
            ∀ f, f ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
              ¬ (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
                  (section18InducedInnerCA input geom tupleD e.1 CA)
                  (section18InducedInnerCB input geom tupleD e.1 CB) e.2 f)
          ∨ section18BAD2' input geom tupleD CA CB hδ hδ1
              (section18InnerThreshold' input δ) e)
          ∨ targetUnexplained e)
        ≤ ((geom.innerSoundnessConstant + 1) + (1 + geom.innerSoundnessConstant)) * δ
            + δ := by
    refine le_trans (Probability.eventProb_or_le _ _) ?_
    exact add_le_add hU hTargetProb
  have hV :
      @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
          (section18ComposedGraph input geom tupleD).fintypeEdge
        (fun e => ∃ i0 ∈ List.range
            (section18InnerListLen input (section18InnerThreshold' input δ)),
          ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
            (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.SatisfiesEdgeUnder
              (CAoutOf j0)
              (section18CBoutAt input geom tupleD dflt CB
                (δ := section18InnerThreshold' input δ) i0) e.1 ∧
            ∀ f, f ∈ (section18_outerSoundnessStep input (geom.outerTuple input tupleD)
                        (section18CBoutAt input geom tupleD dflt CB
                          (δ := section18InnerThreshold' input δ) i0) hAdm hθ1).choose →
              ¬ (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
                  (CAoutOf j0)
                  (section18CBoutAt input geom tupleD dflt CB
                    (δ := section18InnerThreshold' input δ) i0) e.1 f)
        ≤ (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
            * (lemma181TargetThresholdScale input.toLemma181Input * δ) :=
    section18_VBound_twoIndex_exp input geom tupleD dflt CB hδpos hδ1 hθ1 hAdm CAoutOf
  refine le_trans (add_le_add hA hV) (le_of_eq ?_)
  ring
/-- The target-indexed composed list-size profile is polynomial in `1/δ`.

This is the two-index analogue of `section18ComposedListMax'_polynomialWitness`:
the inner factor is bounded at `δ_in'`, while the outer factor is bounded at
`δ/(l_in·l_in^*+1)` using
`section18_outerThresholdWithTargets_denominator_chain`. -/
def section18ComposedListMaxWithTargets_polynomialWitness
    (input : Section18CompositionInput) :
    PolynomialListBoundWitness (section18ComposedListMaxWithTargets input).bound where
  constant :=
    (input.inner_list_polynomial.constant
        * Real.rpow (input.inner_list_polynomial.constant + 2)
            input.inner_list_polynomial.exponent + 1)
      * input.outer_list_polynomial.constant
      * Real.rpow (lemma181TargetThresholdScale input.toLemma181Input)
          input.outer_list_polynomial.exponent
  exponent :=
    ((2 * input.inner_list_polynomial.exponent + 2)
        * input.inner_list_polynomial.exponent)
      + ((((2 * input.inner_list_polynomial.exponent + 2)
              * input.inner_list_polynomial.exponent)
            + (1 + 2 * input.inner_list_polynomial.exponent
                + (2 * input.inner_list_polynomial.exponent + 2)
                  * ((2 ^ input.outer.params.depth : ℕ) : ℝ))) + 1)
        * input.outer_list_polynomial.exponent
  constant_pos := by
    have hcin : 0 < input.inner_list_polynomial.constant :=
      input.inner_list_polynomial.constant_pos
    have hcout : 0 < input.outer_list_polynomial.constant :=
      input.outer_list_polynomial.constant_pos
    have hpow : 0 < Real.rpow (input.inner_list_polynomial.constant + 2)
        input.inner_list_polynomial.exponent :=
      Real.rpow_pos_of_pos (by linarith) _
    have hCb : 0 < input.inner_list_polynomial.constant
        * Real.rpow (input.inner_list_polynomial.constant + 2)
            input.inner_list_polynomial.exponent :=
      mul_pos hcin hpow
    have hK : 0 < lemma181TargetThresholdScale input.toLemma181Input :=
      lemma181TargetThresholdScale_pos input.toLemma181Input
    have hKpow : 0 < Real.rpow (lemma181TargetThresholdScale input.toLemma181Input)
        input.outer_list_polynomial.exponent :=
      Real.rpow_pos_of_pos hK _
    positivity
  exponent_nonneg := by
    have hin : 0 ≤ input.inner_list_polynomial.exponent :=
      input.inner_list_polynomial.exponent_nonneg
    have hout : 0 ≤ input.outer_list_polynomial.exponent :=
      input.outer_list_polynomial.exponent_nonneg
    have hD : 0 ≤ ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by positivity
    have hA :
        0 ≤ (2 * input.inner_list_polynomial.exponent + 2)
            * input.inner_list_polynomial.exponent :=
      mul_nonneg (by nlinarith) hin
    have hB :
        0 ≤ 1 + 2 * input.inner_list_polynomial.exponent
          + (2 * input.inner_list_polynomial.exponent + 2)
            * ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by
      have hprod :
          0 ≤ (2 * input.inner_list_polynomial.exponent + 2)
              * ((2 ^ input.outer.params.depth : ℕ) : ℝ) :=
        mul_nonneg (by nlinarith) hD
      nlinarith
    have hbase :
        0 ≤ ((2 * input.inner_list_polynomial.exponent + 2)
              * input.inner_list_polynomial.exponent)
            + (1 + 2 * input.inner_list_polynomial.exponent
                + (2 * input.inner_list_polynomial.exponent + 2)
                  * ((2 ^ input.outer.params.depth : ℕ) : ℝ)) + 1 := by
      nlinarith
    have hprod :
        0 ≤ (((2 * input.inner_list_polynomial.exponent + 2)
                * input.inner_list_polynomial.exponent)
              + (1 + 2 * input.inner_list_polynomial.exponent
                  + (2 * input.inner_list_polynomial.exponent + 2)
                    * ((2 ^ input.outer.params.depth : ℕ) : ℝ)) + 1)
            * input.outer_list_polynomial.exponent :=
      mul_nonneg hbase hout
    nlinarith
  bound := by
    intro δ hδ0 hδ1
    set X : ℝ := PCP.inverseErrorScale δ with hXdef
    set cin := input.inner_list_polynomial.constant with hcin
    set cout := input.outer_list_polynomial.constant with hcout
    set ein := input.inner_list_polynomial.exponent with hein
    set eout := input.outer_list_polynomial.exponent with heout
    set din : ℝ := section18InnerThreshold' input δ with hdin
    set θ : ℝ := section18OuterThresholdWithTargets input δ with hθ
    set A : ℝ := (2 * ein + 2) * ein with hA
    set B : ℝ :=
      1 + 2 * ein + (2 * ein + 2) * ((2 ^ input.outer.params.depth : ℕ) : ℝ) with hB
    set P : ℝ := A + B with hP
    set Cb : ℝ := cin * Real.rpow (cin + 2) ein with hCb
    set Ktar : ℝ := lemma181TargetThresholdScale input.toLemma181Input with hKtar
    have hXpos : 0 < X := by
      rw [hXdef]
      unfold PCP.inverseErrorScale
      exact div_pos one_pos hδ0
    have hX1 : 1 ≤ X := by
      rw [hXdef]
      unfold PCP.inverseErrorScale
      rw [le_div_iff₀ hδ0]
      linarith
    have hcin_pos : 0 < cin := input.inner_list_polynomial.constant_pos
    have hcout_pos : 0 < cout := input.outer_list_polynomial.constant_pos
    have hein_nn : 0 ≤ ein := input.inner_list_polynomial.exponent_nonneg
    have heout_nn : 0 ≤ eout := input.outer_list_polynomial.exponent_nonneg
    have hA_nn : 0 ≤ A := by
      rw [hA]
      exact mul_nonneg (by linarith) hein_nn
    have hP_nn : 0 ≤ P := by
      rw [hP, hB, hA]
      have hD : 0 ≤ ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by positivity
      nlinarith
    have hdin0 : 0 < din := by
      rw [hdin]
      exact section18InnerThreshold'_pos input hδ0
    have hdin1 : din < 1 := by
      rw [hdin]
      exact section18InnerThreshold'_lt_one input hδ0 hδ1
    have hθ0 : 0 < θ := by
      rw [hθ]
      exact section18OuterThresholdWithTargets_pos input hδ0
    have hθ1 : θ < 1 := by
      rw [hθ]
      exact section18OuterThresholdWithTargets_lt_one input hδ0 hδ1
    have hCb0 : 0 < Cb := by
      rw [hCb]
      exact mul_pos hcin_pos (Real.rpow_pos_of_pos (by linarith) _)
    have hKtar0 : 0 < Ktar := by
      rw [hKtar]
      exact lemma181TargetThresholdScale_pos input.toLemma181Input
    have hXA_ge1 : (1 : ℝ) ≤ Real.rpow X A :=
      Real.one_le_rpow hX1 hA_nn
    have hbin : input.inner.quality.listMax.bound din ≤ Cb * Real.rpow X A := by
      have := section18_innerBound_at_threshold' input hδ0 hδ1
      rw [hdin, hCb, hA, hXdef, hcin, hein]
      exact this
    have hbin_nn : 0 ≤ input.inner.quality.listMax.bound din :=
      le_of_lt (input.inner.quality.listMax.positive _ hdin0 hdin1)
    have hinnerFactor : input.inner.quality.listMax.bound din + 1
        ≤ (Cb + 1) * Real.rpow X A := by
      have h : Cb * Real.rpow X A + 1
          ≤ Cb * Real.rpow X A + Real.rpow X A := by
        linarith
      have hrw : Cb * Real.rpow X A + Real.rpow X A =
          (Cb + 1) * Real.rpow X A := by
        ring
      linarith [hrw ▸ h]
    have hden :
        ((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) *
            (section18TargetOuterListLen input δ : ℝ) + 1)
          ≤ Ktar * Real.rpow X P := by
      rw [hKtar, hP, hA, hB, hXdef, hein]
      exact section18_outerThresholdWithTargets_denominator_chain input hδ0 hδ1
    have hinvθ : PCP.inverseErrorScale θ =
        ((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) *
            (section18TargetOuterListLen input δ : ℝ) + 1) * X := by
      rw [hθ, hXdef]
      unfold section18OuterThresholdWithTargets PCP.inverseErrorScale
      field_simp
    have hinvθ_le :
        PCP.inverseErrorScale θ ≤ Ktar * Real.rpow X (P + 1) := by
      rw [hinvθ]
      have hmul := mul_le_mul_of_nonneg_right hden (le_of_lt hXpos)
      calc
        ((section18InnerListLen input (section18InnerThreshold' input δ) : ℝ) *
              (section18TargetOuterListLen input δ : ℝ) + 1) * X
            ≤ (Ktar * Real.rpow X P) * X := hmul
        _ = Ktar * (Real.rpow X P * X) := by ring
        _ = Ktar * Real.rpow X (P + 1) := by
              have hP1 : Real.rpow X (P + 1) = Real.rpow X P * X := by
                have hadd := Real.rpow_add hXpos P 1
                rw [Real.rpow_one] at hadd
                exact hadd
              rw [hP1]
    have hbout : input.outer.quality.listMax.bound θ
        ≤ cout * Real.rpow (PCP.inverseErrorScale θ) eout := by
      have := input.outer_list_polynomial.bound θ hθ0 hθ1
      rw [hcout, heout]
      exact this
    have hinvθ_pos : 0 < PCP.inverseErrorScale θ := by
      unfold PCP.inverseErrorScale
      exact div_pos one_pos hθ0
    have hrpow_mono :
        Real.rpow (PCP.inverseErrorScale θ) eout
          ≤ Real.rpow (Ktar * Real.rpow X (P + 1)) eout :=
      Real.rpow_le_rpow (le_of_lt hinvθ_pos) hinvθ_le heout_nn
    have hsplit :
        Real.rpow (Ktar * Real.rpow X (P + 1)) eout =
          Real.rpow Ktar eout * Real.rpow X ((P + 1) * eout) := by
      have hmr :
          Real.rpow (Ktar * Real.rpow X (P + 1)) eout =
            Real.rpow Ktar eout * Real.rpow (Real.rpow X (P + 1)) eout :=
        Real.mul_rpow (le_of_lt hKtar0) (le_of_lt (Real.rpow_pos_of_pos hXpos _))
      have hrr : Real.rpow (Real.rpow X (P + 1)) eout =
          Real.rpow X ((P + 1) * eout) :=
        (Real.rpow_mul (le_of_lt hXpos) (P + 1) eout).symm
      rw [hmr, hrr]
    have houterFactor : input.outer.quality.listMax.bound θ
        ≤ cout * Real.rpow Ktar eout * Real.rpow X ((P + 1) * eout) := by
      calc
        input.outer.quality.listMax.bound θ
            ≤ cout * Real.rpow (PCP.inverseErrorScale θ) eout := hbout
        _ ≤ cout * (Real.rpow Ktar eout * Real.rpow X ((P + 1) * eout)) := by
              exact mul_le_mul_of_nonneg_left
                (le_trans hrpow_mono (le_of_eq hsplit)) (le_of_lt hcout_pos)
        _ = cout * Real.rpow Ktar eout * Real.rpow X ((P + 1) * eout) := by ring
    change (input.inner.quality.listMax.bound din + 1)
        * input.outer.quality.listMax.bound θ
      ≤ ((Cb + 1) * cout * Real.rpow Ktar eout)
          * Real.rpow X (A + (P + 1) * eout)
    show (input.inner.quality.listMax.bound din + 1) * input.outer.quality.listMax.bound θ
        ≤ ((Cb + 1) * cout * Real.rpow Ktar eout)
            * Real.rpow X (A + (P + 1) * eout)
    have houter_nn : 0 ≤ input.outer.quality.listMax.bound θ :=
      le_of_lt (input.outer.quality.listMax.positive θ hθ0 hθ1)
    have hmul :
        (input.inner.quality.listMax.bound din + 1) * input.outer.quality.listMax.bound θ
          ≤ ((Cb + 1) * Real.rpow X A)
              * (cout * Real.rpow Ktar eout * Real.rpow X ((P + 1) * eout)) :=
      mul_le_mul hinnerFactor houterFactor houter_nn (by positivity)
    have hXcombine :
        Real.rpow X A * Real.rpow X ((P + 1) * eout)
          = Real.rpow X (A + (P + 1) * eout) :=
      (Real.rpow_add hXpos A ((P + 1) * eout)).symm
    refine le_trans hmul ?_
    calc
      ((Cb + 1) * Real.rpow X A) *
          (cout * Real.rpow Ktar eout * Real.rpow X ((P + 1) * eout))
          = ((Cb + 1) * cout * Real.rpow Ktar eout) *
              (Real.rpow X A * Real.rpow X ((P + 1) * eout)) := by ring
      _ = ((Cb + 1) * cout * Real.rpow Ktar eout) *
            Real.rpow X (A + (P + 1) * eout) := by rw [hXcombine]
      _ ≤ ((Cb + 1) * cout * Real.rpow Ktar eout) *
            Real.rpow X (A + (P + 1) * eout) := le_rfl

/-- **Exponent-form composed list-size polynomial witness.**
Two-index analogue of `section18ComposedListMaxWithTargets_polynomialWitness`, but at the
exponent-form threshold `δ_out = δ^{P+1}`: since `1/δ_out = X^{P+1}` directly
(`section18OuterThresholdWithTargetsExp_inverseErrorScale`), the outer factor is
`l_out(δ_out) ≤ c_out · X^{(P+1)·e_out}` with no `Ktarget` factor (the list scale enters
the soundness constant instead).  Same `exponent` `A + (P+1)·e_out`; the `constant` drops the
`Ktarget^{e_out}` factor present in the division-form witness. -/
def section18ComposedListMaxWithTargetsExp_polynomialWitness
    (input : Section18CompositionInput) :
    PolynomialListBoundWitness (section18ComposedListMaxWithTargetsExp input).bound where
  constant :=
    (input.inner_list_polynomial.constant
        * Real.rpow (input.inner_list_polynomial.constant + 2)
            input.inner_list_polynomial.exponent + 1)
      * input.outer_list_polynomial.constant
  exponent :=
    ((2 * input.inner_list_polynomial.exponent + 2)
        * input.inner_list_polynomial.exponent)
      + ((((2 * input.inner_list_polynomial.exponent + 2)
              * input.inner_list_polynomial.exponent)
            + (1 + 2 * input.inner_list_polynomial.exponent
                + (2 * input.inner_list_polynomial.exponent + 2)
                  * ((2 ^ input.outer.params.depth : ℕ) : ℝ))) + 1)
        * input.outer_list_polynomial.exponent
  constant_pos := by
    have hcin : 0 < input.inner_list_polynomial.constant :=
      input.inner_list_polynomial.constant_pos
    have hcout : 0 < input.outer_list_polynomial.constant :=
      input.outer_list_polynomial.constant_pos
    have hpow : 0 < Real.rpow (input.inner_list_polynomial.constant + 2)
        input.inner_list_polynomial.exponent :=
      Real.rpow_pos_of_pos (by linarith) _
    positivity
  exponent_nonneg := by
    have hin : 0 ≤ input.inner_list_polynomial.exponent :=
      input.inner_list_polynomial.exponent_nonneg
    have hout : 0 ≤ input.outer_list_polynomial.exponent :=
      input.outer_list_polynomial.exponent_nonneg
    have hD : 0 ≤ ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by positivity
    have hA :
        0 ≤ (2 * input.inner_list_polynomial.exponent + 2)
            * input.inner_list_polynomial.exponent :=
      mul_nonneg (by nlinarith) hin
    have hB :
        0 ≤ 1 + 2 * input.inner_list_polynomial.exponent
          + (2 * input.inner_list_polynomial.exponent + 2)
            * ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by
      have hprod :
          0 ≤ (2 * input.inner_list_polynomial.exponent + 2)
              * ((2 ^ input.outer.params.depth : ℕ) : ℝ) :=
        mul_nonneg (by nlinarith) hD
      nlinarith
    have hbase :
        0 ≤ ((2 * input.inner_list_polynomial.exponent + 2)
              * input.inner_list_polynomial.exponent)
            + (1 + 2 * input.inner_list_polynomial.exponent
                + (2 * input.inner_list_polynomial.exponent + 2)
                  * ((2 ^ input.outer.params.depth : ℕ) : ℝ)) + 1 := by
      nlinarith
    have hprod :
        0 ≤ (((2 * input.inner_list_polynomial.exponent + 2)
                * input.inner_list_polynomial.exponent)
              + (1 + 2 * input.inner_list_polynomial.exponent
                  + (2 * input.inner_list_polynomial.exponent + 2)
                    * ((2 ^ input.outer.params.depth : ℕ) : ℝ)) + 1)
            * input.outer_list_polynomial.exponent :=
      mul_nonneg hbase hout
    nlinarith
  bound := by
    intro δ hδ0 hδ1
    set X : ℝ := PCP.inverseErrorScale δ with hXdef
    set cin := input.inner_list_polynomial.constant with hcin
    set cout := input.outer_list_polynomial.constant with hcout
    set ein := input.inner_list_polynomial.exponent with hein
    set eout := input.outer_list_polynomial.exponent with heout
    set din : ℝ := section18InnerThreshold' input δ with hdin
    set θ : ℝ := section18OuterThresholdWithTargetsExp input δ with hθ
    set A : ℝ := (2 * ein + 2) * ein with hA
    set B : ℝ :=
      1 + 2 * ein + (2 * ein + 2) * ((2 ^ input.outer.params.depth : ℕ) : ℝ) with hB
    set P : ℝ := A + B with hP
    set Cb : ℝ := cin * Real.rpow (cin + 2) ein with hCb
    have hXpos : 0 < X := by
      rw [hXdef]; unfold PCP.inverseErrorScale; exact div_pos one_pos hδ0
    have hX1 : 1 ≤ X := by
      rw [hXdef]; unfold PCP.inverseErrorScale; rw [le_div_iff₀ hδ0]; linarith
    have hcin_pos : 0 < cin := input.inner_list_polynomial.constant_pos
    have hcout_pos : 0 < cout := input.outer_list_polynomial.constant_pos
    have hein_nn : 0 ≤ ein := input.inner_list_polynomial.exponent_nonneg
    have heout_nn : 0 ≤ eout := input.outer_list_polynomial.exponent_nonneg
    have hA_nn : 0 ≤ A := by rw [hA]; exact mul_nonneg (by linarith) hein_nn
    have hP_nn : 0 ≤ P := by
      rw [hP, hB, hA]
      have hD : 0 ≤ ((2 ^ input.outer.params.depth : ℕ) : ℝ) := by positivity
      nlinarith
    have hdin0 : 0 < din := by rw [hdin]; exact section18InnerThreshold'_pos input hδ0
    have hdin1 : din < 1 := by rw [hdin]; exact section18InnerThreshold'_lt_one input hδ0 hδ1
    have hθ0 : 0 < θ := by rw [hθ]; exact section18OuterThresholdWithTargetsExp_pos input hδ0
    have hθ1 : θ < 1 := by rw [hθ]; exact section18OuterThresholdWithTargetsExp_lt_one input hδ0 hδ1
    have hCb0 : 0 < Cb := by
      rw [hCb]; exact mul_pos hcin_pos (Real.rpow_pos_of_pos (by linarith) _)
    have hbin : input.inner.quality.listMax.bound din ≤ Cb * Real.rpow X A := by
      have := section18_innerBound_at_threshold' input hδ0 hδ1
      rw [hdin, hCb, hA, hXdef, hcin, hein]
      exact this
    have hinnerFactor : input.inner.quality.listMax.bound din + 1
        ≤ (Cb + 1) * Real.rpow X A := by
      have hXA_ge1 : (1 : ℝ) ≤ Real.rpow X A := Real.one_le_rpow hX1 hA_nn
      have h : Cb * Real.rpow X A + 1 ≤ Cb * Real.rpow X A + Real.rpow X A := by linarith
      have hrw : Cb * Real.rpow X A + Real.rpow X A = (Cb + 1) * Real.rpow X A := by ring
      linarith [hbin, hrw ▸ h]
    have hinvθ : PCP.inverseErrorScale θ = Real.rpow X (P + 1) := by
      have h := section18OuterThresholdWithTargetsExp_inverseErrorScale input hδ0
      rw [hθ, h, hXdef, hP, hB, hA, hein]
    have hbout : input.outer.quality.listMax.bound θ
        ≤ cout * Real.rpow (PCP.inverseErrorScale θ) eout := by
      have := input.outer_list_polynomial.bound θ hθ0 hθ1
      rw [hcout, heout]; exact this
    have houterFactor : input.outer.quality.listMax.bound θ
        ≤ cout * Real.rpow X ((P + 1) * eout) := by
      rw [hinvθ] at hbout
      have hrr : Real.rpow (Real.rpow X (P + 1)) eout = Real.rpow X ((P + 1) * eout) :=
        (Real.rpow_mul (le_of_lt hXpos) (P + 1) eout).symm
      rw [hrr] at hbout
      exact hbout
    show (input.inner.quality.listMax.bound din + 1) * input.outer.quality.listMax.bound θ
        ≤ ((Cb + 1) * cout) * Real.rpow X (A + (P + 1) * eout)
    have houter_nn : 0 ≤ input.outer.quality.listMax.bound θ :=
      le_of_lt (input.outer.quality.listMax.positive θ hθ0 hθ1)
    have hmul :
        (input.inner.quality.listMax.bound din + 1) * input.outer.quality.listMax.bound θ
          ≤ ((Cb + 1) * Real.rpow X A) * (cout * Real.rpow X ((P + 1) * eout)) :=
      mul_le_mul hinnerFactor houterFactor houter_nn
        (mul_nonneg (by linarith [hCb0]) (Real.rpow_nonneg hXpos.le A))
    have hXcombine :
        Real.rpow X A * Real.rpow X ((P + 1) * eout)
          = Real.rpow X (A + (P + 1) * eout) :=
      (Real.rpow_add hXpos A ((P + 1) * eout)).symm
    refine le_trans hmul ?_
    calc
      ((Cb + 1) * Real.rpow X A) * (cout * Real.rpow X ((P + 1) * eout))
          = ((Cb + 1) * cout) * (Real.rpow X A * Real.rpow X ((P + 1) * eout)) := by ring
      _ = ((Cb + 1) * cout) * Real.rpow X (A + (P + 1) * eout) := by rw [hXcombine]
      _ ≤ ((Cb + 1) * cout) * Real.rpow X (A + (P + 1) * eout) := le_rfl

/-- Field-projection accessor for `section18ComposedListMaxWithTargetsExp_polynomialWitness`'s
`constant`, verbatim from the `where`-clause: lets callers substitute concrete numeral
values for `input.inner_list_polynomial.constant`/`.exponent`/`input.outer_list_polynomial.constant`
via `rw` without re-deriving the definitional unfolding. -/
theorem section18ComposedListMaxWithTargetsExp_polynomialWitness_constant_eq
    (input : Section18CompositionInput) :
    (section18ComposedListMaxWithTargetsExp_polynomialWitness input).constant
      = (input.inner_list_polynomial.constant
            * Real.rpow (input.inner_list_polynomial.constant + 2)
                input.inner_list_polynomial.exponent + 1)
          * input.outer_list_polynomial.constant :=
  rfl

/-- Field-projection accessor for `section18ComposedListMaxWithTargetsExp_polynomialWitness`'s
`exponent`, verbatim from the `where`-clause. -/
theorem section18ComposedListMaxWithTargetsExp_polynomialWitness_exponent_eq
    (input : Section18CompositionInput) :
    (section18ComposedListMaxWithTargetsExp_polynomialWitness input).exponent
      = ((2 * input.inner_list_polynomial.exponent + 2)
            * input.inner_list_polynomial.exponent)
          + ((((2 * input.inner_list_polynomial.exponent + 2)
                  * input.inner_list_polynomial.exponent)
                + (1 + 2 * input.inner_list_polynomial.exponent
                    + (2 * input.inner_list_polynomial.exponent + 2)
                      * ((2 ^ input.outer.params.depth : ℕ) : ℝ))) + 1)
            * input.outer_list_polynomial.exponent :=
  rfl

/-- **Global projection-list length, polynomial reabsorption**:
`l'_in = section18ProjLenBoundGlobal input δ ≤ (c_in+2)·X^(1+2e_in)` with `X = 1/δ`.
From `1/δ_in' = (l'_in+1)·X` (the `δ_in' = δ/(l'_in+1)` definition) and
`1/δ_in' ≤ (c_in+2)·X^(2e_in+2)` (`section18InnerThreshold'_inv_le`), cancel one `X`. -/
theorem section18ProjLenBoundGlobal_rpow_le (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (section18ProjLenBoundGlobal input δ : ℝ)
      ≤ (input.inner_list_polynomial.constant + 2)
          * Real.rpow (PCP.inverseErrorScale δ)
              (1 + 2 * input.inner_list_polynomial.exponent) := by
  set X : ℝ := PCP.inverseErrorScale δ with hXdef
  set cin := input.inner_list_polynomial.constant with hcin
  set ein := input.inner_list_polynomial.exponent with hein
  have hXpos : 0 < X := by rw [hXdef]; unfold PCP.inverseErrorScale; exact div_pos one_pos hδ0
  set lglob : ℝ := (section18ProjLenBoundGlobal input δ : ℝ) with hlglob
  have hlglob0 : 0 ≤ lglob := Nat.cast_nonneg _
  have hinvθ : PCP.inverseErrorScale (section18InnerThreshold' input δ) = (lglob + 1) * X := by
    unfold PCP.inverseErrorScale section18InnerThreshold'
    rw [hXdef, hlglob]
    unfold PCP.inverseErrorScale
    field_simp
  have hinv : PCP.inverseErrorScale (section18InnerThreshold' input δ)
      ≤ (cin + 2) * Real.rpow X (2 * ein + 2) := by
    rw [hcin, hein, hXdef]; exact section18InnerThreshold'_inv_le input hδ0 hδ1
  rw [hinvθ] at hinv
  have hXr : Real.rpow X (2 * ein + 2) = Real.rpow X (2 * ein + 1) * X := by
    have hadd := Real.rpow_add hXpos (2 * ein + 1) 1
    rw [Real.rpow_one] at hadd
    rw [show (2 : ℝ) * ein + 2 = (2 * ein + 1) + 1 by ring]
    rw [show Real.rpow X ((2 * ein + 1) + 1) = X ^ ((2 * ein + 1) + 1) from rfl,
        show Real.rpow X (2 * ein + 1) = X ^ (2 * ein + 1) from rfl, hadd]
  rw [hXr] at hinv
  have hcancel : (lglob + 1) ≤ (cin + 2) * Real.rpow X (2 * ein + 1) := by
    have h2 : (lglob + 1) * X ≤ ((cin + 2) * Real.rpow X (2 * ein + 1)) * X := by
      calc (lglob + 1) * X ≤ (cin + 2) * (Real.rpow X (2 * ein + 1) * X) := hinv
        _ = ((cin + 2) * Real.rpow X (2 * ein + 1)) * X := by ring
    exact le_of_mul_le_mul_right h2 hXpos
  have hexp : (2 : ℝ) * ein + 1 = 1 + 2 * ein := by ring
  rw [hexp] at hcancel
  linarith [hcancel]

/-- **Inner list-decoder list length**: the inner list-decode
`section18InnerMsgs'` at threshold `δin ≥ inner.deltaMin` has length
`≤ inner.quality.listMax.bound δin` (the inner uniform list-decoder length clause). -/
theorem section18InnerMsgs'_len_le (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δin : ℝ} (hδin : input.inner.quality.deltaMin ≤ δin) (hδin1 : δin < 1)
    (e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge) :
    ((section18InnerMsgs' input geom tupleD CB δin e_out).length : ℝ)
      ≤ input.inner.quality.listMax.bound δin := by
  have := (input.inner.output_uniformListDecoding
    (section18FiberTuple input geom tupleD e_out)
    (section18InducedInnerCB input geom tupleD e_out CB)
    hδin hδin1).1
  simpa [section18InnerMsgs'] using this

/-- **§9 inner-code distance smallness core** (`U·K ≤ δ^(2+4e_in+2e_in²)`).
From the composed `δ_min ≤ δ`, the leading inner-code-distance smallness component
`(U·K)^c ≤ δ` (with `U := d'/|𝔽| + 1/|𝕃|` the inner-code relative-agreement bound and
`K := (c_in+2)·c_in·(c_in+2)^{e_in}` the product reabsorption constant) plus the smallness
`U·K < 1` give `U·K ≤ δ^(2+4e_in+2e_in²)` (`rpow_le_of_rpow_le_of_small'` at exponent
`2+4e_in+2e_in²`, since `c = 1/denom ≤ 1/(2+4e_in+2e_in²)` by
`lemma181ExplicitExponentDenominator_habs1`).  The `U = 0` case is trivial (`0 ≤ δ^p`). -/
theorem section18_codeSmall_bound (input : Section18CompositionInput)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : (section18ComposedQuality input).deltaMin ≤ δ) :
    (((input.inner.source.rm.decodingDegree : ℝ) / (input.inner.source.rm.fieldCard : ℝ)
        + 1 / (input.inner.source.subfieldCard : ℝ))
      * ((input.inner_list_polynomial.constant + 2)
          * (input.inner_list_polynomial.constant
              * Real.rpow (input.inner_list_polynomial.constant + 2)
                  input.inner_list_polynomial.exponent)))
      ≤ Real.rpow δ
          (2 + 4 * input.inner_list_polynomial.exponent
             + 2 * input.inner_list_polynomial.exponent ^ 2) := by
  set ein := input.inner_list_polynomial.exponent with hein
  set cin := input.inner_list_polynomial.constant with hcin
  set c := lemma181ExplicitExponent input.toLemma181Input with hc
  set U : ℝ := (input.inner.source.rm.decodingDegree : ℝ) / (input.inner.source.rm.fieldCard : ℝ)
      + 1 / (input.inner.source.subfieldCard : ℝ) with hU
  set K : ℝ := (cin + 2) * (cin * Real.rpow (cin + 2) ein) with hK
  set B := U * K with hB
  have hcin_pos : 0 < cin := input.inner_list_polynomial.constant_pos
  have hein_nn : 0 ≤ ein := input.inner_list_polynomial.exponent_nonneg
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hK0 : 0 < K := by
    rw [hK]
    have : 0 < cin * Real.rpow (cin + 2) ein :=
      mul_pos hcin_pos (Real.rpow_pos_of_pos (by linarith) _)
    positivity
  have hsmall : B < 1 := by rw [hB, hU, hK, hcin, hein]; exact input.inner_code_small
  set p : ℝ := 2 + 4 * ein + 2 * ein ^ 2 with hp
  have hp0 : 0 < p := by rw [hp]; nlinarith [sq_nonneg ein, hein_nn]
  rcases eq_or_lt_of_le hU0 with hUz | hUpos
  · have hB0eq : B = 0 := by rw [hB, ← hUz]; ring
    rw [hB0eq]
    exact le_of_lt (Real.rpow_pos_of_pos hδ0 p)
  · have hB0 : 0 < B := by rw [hB]; exact mul_pos hUpos hK0
    have hcomp : Real.rpow B c ≤ δ := by
      have := lemma181CompositionDeltaMin_codeSmall_le input.toLemma181Input
        (c := c) (δ := δ) (by rw [hc]; exact h)
      rw [hB, hU, hK, hcin, hein]; exact this
    have hcle : c ≤ 1 / p := by
      have hden : p ≤ lemma181ExplicitExponentDenominator input.toLemma181Input := by
        have := lemma181ExplicitExponentDenominator_habs1 input.toLemma181Input
        rw [hp, hein]; exact this
      rw [hc]
      unfold lemma181ExplicitExponent
      rw [div_le_div_iff₀ (lemma181ExplicitExponentDenominator_pos input.toLemma181Input) hp0]
      linarith
    exact rpow_le_of_rpow_le_of_small' hB0 hsmall hp0 hcle hcomp

/-- **The §18 absorption `habs1`** (the inner-code distance
setting `l'_in·l_in·ρ ≤ δ`).  At the inner threshold `δ_in' = section18InnerThreshold' input δ`:
the inner-code relative distance `ρ = geom.innerCodeRelativeDistance ≤ U := d'/|𝔽| + 1/|𝕃|`
(`innerCodeRelativeDistance_le`), so it suffices `l'_in·l_in(δ_in')·U ≤ δ`.  With
`l'_in ≤ (c_in+2)·X^(1+2e_in)` (`section18ProjLenBoundGlobal_rpow_le`),
`l_in(δ_in') ≤ K_in·X^(2e_in+2e_in²)` (`section18InnerMsgs'_len_le` +
`section18_innerBound_at_threshold'`, `K_in := c_in·(c_in+2)^{e_in}`), the product
`l'_in·l_in ≤ K·X^(1+4e_in+2e_in²)` (`K := (c_in+2)·K_in`); and `U·K ≤ δ^(2+4e_in+2e_in²)`
(`section18_codeSmall_bound`), so `U·K·X^(1+4e_in+2e_in²) = δ·(δ^p·X^p) = δ`. -/
theorem section18_habs1 (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) :
    Section18OuterAbsorptionBundle' input geom tupleD CA CB hδ hδ1
      (δin := section18InnerThreshold' input δ) := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (section18ComposedQuality input).deltaMin_pos hδ
  intro e_out
  set X : ℝ := PCP.inverseErrorScale δ with hXdef
  set cin := input.inner_list_polynomial.constant with hcin
  set ein := input.inner_list_polynomial.exponent with hein
  set din := section18InnerThreshold' input δ with hdin
  have hXpos : 0 < X := by rw [hXdef]; unfold PCP.inverseErrorScale; exact div_pos one_pos hδ0
  have hcin_pos : 0 < cin := input.inner_list_polynomial.constant_pos
  have hein_nn : 0 ≤ ein := input.inner_list_polynomial.exponent_nonneg
  set U : ℝ := (input.inner.source.rm.decodingDegree : ℝ) / (input.inner.source.rm.fieldCard : ℝ)
      + 1 / (input.inner.source.subfieldCard : ℝ) with hU
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hρ : geom.innerCodeRelativeDistance ≤ U := by rw [hU]; exact geom.innerCodeRelativeDistance_le
  set lprime : ℝ := ((section18ProjList input geom tupleD CA hδ hδ1 e_out).length : ℝ) with hlprime
  have hlprime0 : 0 ≤ lprime := Nat.cast_nonneg _
  have hlprime_glob : lprime ≤ (section18ProjLenBoundGlobal input δ : ℝ) :=
    section18ProjList_len_le_global input geom tupleD CA CB hδ hδ1 e_out
  have hlprime_rpow : lprime ≤ (cin + 2) * Real.rpow X (1 + 2 * ein) := by
    refine le_trans hlprime_glob ?_
    rw [hcin, hein, hXdef]; exact section18ProjLenBoundGlobal_rpow_le input hδ0 hδ1
  set lin : ℝ := ((section18InnerMsgs' input geom tupleD CB din e_out).length : ℝ) with hlin
  have hlin0 : 0 ≤ lin := Nat.cast_nonneg _
  have hdin_adm : input.inner.quality.deltaMin ≤ din :=
    section18_innerThresholdAdmissible input hδ0 hδ1 hδ
  have hdin1 : din < 1 := section18InnerThreshold'_lt_one input hδ0 hδ1
  set Kin : ℝ := cin * Real.rpow (cin + 2) ein with hKin
  have hKin0 : 0 < Kin := by rw [hKin]; exact mul_pos hcin_pos (Real.rpow_pos_of_pos (by linarith) _)
  have hlin_bound : lin ≤ input.inner.quality.listMax.bound din :=
    section18InnerMsgs'_len_le input geom tupleD CB hdin_adm hdin1 e_out
  have hinnerB : input.inner.quality.listMax.bound din
      ≤ Kin * Real.rpow X (2 * ein + 2 * ein ^ 2) := by
    have h := section18_innerBound_at_threshold' input hδ0 hδ1
    rw [hdin, hKin, hXdef, hcin, hein]
    have hExpEq : (2 * input.inner_list_polynomial.exponent + 2)
          * input.inner_list_polynomial.exponent
        = 2 * input.inner_list_polynomial.exponent
            + 2 * input.inner_list_polynomial.exponent ^ 2 := by ring
    rw [hExpEq] at h
    calc input.inner.quality.listMax.bound (section18InnerThreshold' input δ)
        ≤ input.inner_list_polynomial.constant
            * Real.rpow (input.inner_list_polynomial.constant + 2)
                input.inner_list_polynomial.exponent
            * Real.rpow (PCP.inverseErrorScale δ)
                (2 * input.inner_list_polynomial.exponent
                  + 2 * input.inner_list_polynomial.exponent ^ 2) := h
      _ = (input.inner_list_polynomial.constant
            * Real.rpow (input.inner_list_polynomial.constant + 2)
                input.inner_list_polynomial.exponent)
            * Real.rpow (PCP.inverseErrorScale δ)
                (2 * input.inner_list_polynomial.exponent
                  + 2 * input.inner_list_polynomial.exponent ^ 2) := by ring
  have hlin_rpow : lin ≤ Kin * Real.rpow X (2 * ein + 2 * ein ^ 2) := le_trans hlin_bound hinnerB
  set K : ℝ := (cin + 2) * Kin with hKdef
  have hUK : U * K ≤ Real.rpow δ (2 + 4 * ein + 2 * ein ^ 2) := by
    rw [hU, hKdef, hKin, hcin, hein]; exact section18_codeSmall_bound input hδ0 hδ1 hδ
  have hgoal_U : lprime * (lin * U) ≤ δ := by
    set p : ℝ := 1 + 4 * ein + 2 * ein ^ 2 with hp
    set Xp1 := Real.rpow X (1 + 2 * ein) with hXp1def
    set Xp2 := Real.rpow X (2 * ein + 2 * ein ^ 2) with hXp2def
    have hprod_exp : Xp1 * Xp2 = Real.rpow X p := by
      have hpeq : (1 + 2 * ein) + (2 * ein + 2 * ein ^ 2) = p := by rw [hp]; ring
      rw [hXp1def, hXp2def,
          show Real.rpow X (1 + 2 * ein) = X ^ (1 + 2 * ein) from rfl,
          show Real.rpow X (2 * ein + 2 * ein ^ 2) = X ^ (2 * ein + 2 * ein ^ 2) from rfl,
          show Real.rpow X p = X ^ p from rfl, ← Real.rpow_add hXpos, hpeq]
    have hlprod : lprime * lin ≤ K * Real.rpow X p := by
      have hXp1_0 : 0 ≤ Xp1 := by rw [hXp1def]; exact le_of_lt (Real.rpow_pos_of_pos hXpos _)
      have h1 : lprime * lin ≤ ((cin + 2) * Xp1) * (Kin * Xp2) := by
        apply mul_le_mul hlprime_rpow hlin_rpow hlin0
        exact mul_nonneg (by linarith [hcin_pos]) hXp1_0
      have h2 : ((cin + 2) * Xp1) * (Kin * Xp2) = K * (Xp1 * Xp2) := by rw [hKdef]; ring
      rw [h2, hprod_exp] at h1
      exact h1
    have hreassoc : lprime * (lin * U) = (lprime * lin) * U := by ring
    rw [hreassoc]
    have hstep : (lprime * lin) * U ≤ (K * Real.rpow X p) * U :=
      mul_le_mul_of_nonneg_right hlprod hU0
    refine le_trans hstep ?_
    have hcomm : (K * Real.rpow X p) * U = (U * K) * Real.rpow X p := by ring
    rw [hcomm]
    have hXp0 : 0 ≤ Real.rpow X p := le_of_lt (Real.rpow_pos_of_pos hXpos _)
    have hexp : (2 + 4 * ein + 2 * ein ^ 2 : ℝ) = 1 + p := by rw [hp]; ring
    have hstep2 : (U * K) * Real.rpow X p
        ≤ Real.rpow δ (2 + 4 * ein + 2 * ein ^ 2) * Real.rpow X p :=
      mul_le_mul_of_nonneg_right hUK hXp0
    refine le_trans hstep2 ?_
    rw [hexp]
    have hδp_split : Real.rpow δ (1 + p) = δ * Real.rpow δ p := by
      have := Real.rpow_add hδ0 1 p
      rw [Real.rpow_one] at this; exact this
    rw [hδp_split]
    have hprodA : Real.rpow δ p * Real.rpow X p = 1 := by
      rw [hXdef]
      have h2 := (Real.mul_rpow (le_of_lt hδ0) (by positivity : (0:ℝ) ≤ 1 / δ) (z := p)).symm
      unfold PCP.inverseErrorScale
      rw [show δ * (1 / δ) = 1 by rw [mul_one_div, div_self (ne_of_gt hδ0)], Real.one_rpow] at h2
      exact h2
    refine le_of_eq ?_
    calc δ * Real.rpow δ p * Real.rpow X p
        = δ * (Real.rpow δ p * Real.rpow X p) := by ring
      _ = δ * 1 := by rw [hprodA]
      _ = δ := mul_one δ
  show lprime * (lin * geom.innerCodeRelativeDistance) ≤ δ
  refine le_trans ?_ hgoal_U
  apply mul_le_mul_of_nonneg_left _ hlprime0
  apply mul_le_mul_of_nonneg_left hρ hlin0

/-- **The §9 data for the §18 composition.**
The two facts that `section18_soundnessCoreWithTargets` uses beyond the geometry, for a fixed
`(input, geom, tupleD)`: the per-slot read law `Section18ReadBridge` and the σ-construction of the
target outer assignments with the Tree-Path unexplained event (Proposition 18.4(a)).  This is a
separate structure rather than a `Section18Geometry` field because it references
`section18ComposedGraph`/`section18OuterThreshold` and the propositions above, all defined after
the geometry.  Passing a `Section18Section9` to `section18ComposedEdgeReadingLDRC` gives the
composed soundness via the two-index core.  The threshold admissibilities and the absorption
`habs1` are proved separately (`section18_innerThresholdAdmissible`,
`section18_outerThresholdWithTargetsAdmissible_exp`, `section18_habs1`). -/
structure Section18Section9 (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point) where
  /-- The per-slot read law `Section18ReadBridge`, for every pair of assignments `CB`, `CA`. -/
  readBridge : ∀ (CB : (section18ComposedGraph input geom tupleD).B →
        input.inner.uniformStructure.SigmaB.Decoded)
      (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded),
      Section18ReadBridge input geom tupleD CA CB
  /-- The target-outer-assignment satisfying family with the paper's second index
  `j0 ∈ [l_in^*]` and Tree-Path unexplained event (Proposition 18.4(a)). -/
  outerTargetSat : ∀ (CB : (section18ComposedGraph input geom tupleD).B →
        input.inner.uniformStructure.SigmaB.Decoded) {δ : ℝ}
      (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1),
      Section18OuterTargetSatWithUnexplained input geom tupleD CB hδ hδ1
        (δin := section18InnerThreshold' input δ)

/-- **Composed soundness from the §9 data.**  Given `Section18Section9`, for every right
assignment `CB` and `δ ≥ δ_min^◇` with `δ < 1` there is a composed message list of length
`≤ (l_in(δ_in') + 1)·l_out(δ_out)` (exponent-form `δ_out`) such that, for every left
assignment, the probability that a composed edge is satisfied but reads none of the messages is
at most `((2·innerSC + 3) + outerSC·Ktarget)·δ`.  The threshold admissibilities and `habs1` are
supplied by the theorems proved above. -/
theorem section18_section9_feeds_soundness_exp (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (s9 : Section18Section9 input geom tupleD)
    (CB : (section18ComposedGraph input geom tupleD).B → input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) :
    ∃ messages : List geom.composedDomain.Decoded,
      (messages.length : ℝ) ≤
          (input.inner.quality.listMax.bound (section18InnerThreshold' input δ) + 1)
            * input.outer.quality.listMax.bound (section18OuterThresholdWithTargetsExp input δ) ∧
        ∀ CA : (section18ComposedGraph input geom tupleD).A →
            (section18ComposedSigmaA input).Decoded,
          @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
              (section18ComposedGraph input geom tupleD).fintypeEdge
            (fun e => (section18ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e ∧
              ∀ f, f ∈ messages → ¬ ∀ j : Fin input.outer.tupleArity,
                section18ComposedEval input geom tupleD e
                    (CA ((section18ComposedGraph input geom tupleD).left e)) j
                  = f.1 (tupleD (section18ComposedTupleIndex input geom tupleD e) j))
            ≤ ((((2 * geom.innerSoundnessConstant + 2) + 1) +
                (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
                  * lemma181TargetThresholdScale input.toLemma181Input)) * δ := by
  classical
  have := geom.innerSourceDecodedNonempty
  have hδpos : 0 < δ := lt_of_lt_of_le (section18ComposedQuality input).deltaMin_pos hδ
  exact section18_soundnessCoreWithTargets_exp input geom tupleD (Classical.arbitrary _) CB hδ hδ1
    (section18_innerThresholdAdmissible input hδpos hδ1 hδ)
    (fun CA => section18_messageReadIdentity input geom tupleD CA CB (s9.readBridge CB CA))
    (s9.outerTargetSat CB hδ hδ1)
    (fun CA => section18_habs1 input geom tupleD CA CB hδ hδ1)

/--
The composed edge-reading bipartite LDRC for a fixed tuple (Definition 6.12):
left vertices `A_out × A_in`, right vertices `B_out × B_in`, edges from the
product of an outer edge and an inner edge (paper step 4),
left alphabet `section18ComposedSigmaA input`, right alphabet `Σ_{B_in}`,
evaluation truncated to the k vertex-queried positions (paper step 7), and
the tree-SAT constraint `sat_G` (paper step 8).

`completeness` follows from the outer and inner uniform encodings; `soundness` is the
Proposition 18.2–18.4 list-decoding argument.  The projection step
(Prop 18.3) is `section18_projectionStep` (Prop 6.11 on `section18InnerGeneric`)
and the satisfaction step (Prop 18.4) is
`section18_satisfactionStep` (the tree-path extraction).  The
§9 data `Section18Section9` supplies the read law and target outer assignments needed
to combine these into the target-outer-assignment bound (Prop 18.2).
-/
def section18ComposedEdgeReadingLDRC (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (s9 : Section18Section9 input geom tupleD) :
    EdgeReadingLDRC geom.composedDomain input.outer.tupleArity input.outer.tupleCount tupleD where
  SigmaA := section18ComposedSigmaA input
  SigmaB := input.inner.uniformStructure.SigmaB
  graph := section18ComposedGraph input geom tupleD
  tupleIndex := section18ComposedTupleIndex input geom tupleD
  -- The Σ-edge tuple-multiplicity (paper step 7): `tupleMult_out ·
  -- degRight_out · |A_in| · degLeft_in`.
  tupleMultiplicity :=
    (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleMultiplicity *
      input.outer.params.degRight *
      Fintype.card input.inner.uniformStructure.A *
      input.inner.params.degLeft
  tupleMultiplicity_pos := by
    have := geom.innerANonempty
    have hA : 0 < Fintype.card input.inner.uniformStructure.A := Fintype.card_pos
    exact Nat.mul_pos
      (Nat.mul_pos
        (Nat.mul_pos
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleMultiplicity_pos
          input.outer.params.degRight_pos)
        hA)
      input.inner.params.degLeft_pos
  tupleIndex_regular := fun i => section18_composedTupleIndexRegular input geom tupleD i
  eval := section18ComposedEval input geom tupleD
  quality := section18ComposedQualityExp input
  -- The `O(δ)` soundness constant of Proposition 18.2 (exponent form): the projection
  -- step `(2·innerSoundnessConstant + 2)`, the Tree-Path unexplained event `1`, and the outer
  -- `soundnessConstant` scaled by the list-product `Ktarget = lemma181TargetThresholdScale`,
  -- which enters here rather than the threshold or the field size
  -- (paper Lemma 18.1 / Prop 18.2 telescoping `δ_out·l_in·l_in^* = O(δ)`).
  soundnessConstant :=
    ((2 * geom.innerSoundnessConstant + 2) + 1) +
      (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
        * lemma181TargetThresholdScale input.toLemma181Input
  soundnessConstant_pos := by
    have hin : (0 : ℝ) ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
    have hout : 0 < (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant :=
      (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant_pos
    have hK : 0 < lemma181TargetThresholdScale input.toLemma181Input :=
      lemma181TargetThresholdScale_pos input.toLemma181Input
    have : 0 < (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
        * lemma181TargetThresholdScale input.toLemma181Input := mul_pos hout hK
    linarith
  completeness := fun f => by
    classical
    -- `CA(⟨a_out,a_in⟩)(ξ_out) := leftEncoder (queried points of ⟨a_out,ξ_out⟩) (left codeword)
    --   (a_in)`, packaged as a function-space encoded label;
    -- `CB(⟨b_out,b_in⟩) := rightEncoder (right codeword of b_out) (b_in)`.
    refine ⟨fun a => ⟨fun p =>
        (input.inner.uniformMaps.leftEncoder
          (section18QueriedPoints input geom tupleD a.1 p.1)
          (geom.innerLeftCodeword f (geom.outerTuple input tupleD) a.1 p.1) a.2).1 p.2,
        fun w => (input.inner.uniformMaps.leftEncoder
          (section18QueriedPoints input geom tupleD a.1 w)
          (geom.innerLeftCodeword f (geom.outerTuple input tupleD) a.1 w) a.2).2⟩,
      fun b => input.inner.uniformMaps.rightEncoder
        (geom.innerRightCodeword f (geom.outerTuple input tupleD) b.1) b.2,
      ?_⟩
    intro e
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- tree-SAT: the 𝕃-node assignment `nodeVal` (the Hadamard
      -- projection at `a_in` of the outer tree assignment) is supplied by
      -- `satisfaction_consistency`.  For the bound `ξ_out`, an inner edge in the
      -- `ξ_out`-instance with `left = a_in` (obtained from `output_leftDegree_eq = degLeft
      -- > 0`) lets `output_uniformEncoding`'s eval clause at `section18PathSlot h` rewrite
      -- the composed eval to the codeword at the path queried point; `hnode` then closes.
      obtain ⟨e_out, e_in⟩ := e
      obtain ⟨nodeVal, hnode⟩ := geom.satisfaction_consistency f tupleD
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
        ((section18InnerInstance input geom tupleD e_out).left e_in)
      refine ⟨nodeVal, fun ξ_out h => ?_⟩
      classical
      let : Fintype (input.inner.instanceOf
          (section18QueriedPoints input geom tupleD
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
            ξ_out)).Edge :=
        (input.inner.instanceOf (section18QueriedPoints input geom tupleD
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
          ξ_out)).fintypeEdge
      obtain ⟨⟨e_in', he'⟩⟩ := (Fintype.card_pos_iff
        (α := {e' : (input.inner.instanceOf
            (section18QueriedPoints input geom tupleD
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
              ξ_out)).Edge //
            (input.inner.instanceOf (section18QueriedPoints input geom tupleD
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
              ξ_out)).left e'
              = (section18InnerInstance input geom tupleD e_out).left e_in})).mp
        (by
          have hdeg := input.inner.output_leftDegree_eq
            (section18QueriedPoints input geom tupleD
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
              ξ_out)
            ((section18InnerInstance input geom tupleD e_out).left e_in)
          simp only [UniformLeftReaderLDRC.leftDegreeAt] at hdeg
          rw [hdeg]
          exact input.inner.params.degLeft_pos)
      have henc := (input.inner.output_uniformEncoding
        (section18QueriedPoints input geom tupleD
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out) ξ_out)
        (geom.innerLeftCodeword f (geom.outerTuple input tupleD)
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out) ξ_out)
        e_in').2 (section18PathSlot input h)
      rw [he'] at henc
      refine henc.trans ?_
      simp only [section18QueriedPoints, section18PathSlot, Equiv.apply_symm_apply]
      exact hnode ξ_out h
    · -- projection: the composed proj is the inner proj of the
      -- restricted left label, which `output_uniformEncoding` sends to the inner
      -- right encoder of the left codeword = (by `innerCodeword_consistency`) the
      -- right encoder of the right codeword = `C_B`.
      obtain ⟨e_out, e_in⟩ := e
      have henc := (input.inner.output_uniformEncoding
        (section18QueriedPoints input geom tupleD
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
          (geom.readerOmega (geom.outerTuple input tupleD)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out)))
        (geom.innerLeftCodeword f (geom.outerTuple input tupleD)
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
          (geom.readerOmega (geom.outerTuple input tupleD)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out)))
        e_in).1.2
      refine henc.trans ?_
      rw [geom.innerCodeword_consistency f (geom.outerTuple input tupleD) e_out]
      rfl
    · -- reading: the composed eval at the vertex slots is the
      -- inner eval, which `output_uniformEncoding` sends to the left codeword at
      -- the queried points; tied to `f` by the reading-consistency spec.
      intro q
      obtain ⟨e_out, e_in⟩ := e
      refine (congrArg geom.composedValueEquiv
        ((input.inner.output_uniformEncoding
          (section18QueriedPoints input geom tupleD
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
            (geom.readerOmega (geom.outerTuple input tupleD)
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out)))
          (geom.innerLeftCodeword f (geom.outerTuple input tupleD)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)
            (geom.readerOmega (geom.outerTuple input tupleD)
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e_out)))
          e_in).2 (section18VertexSlot input
            ((geom.outEdges (geom.outerTuple input tupleD)
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out)).symm
              ⟨e_out, rfl⟩) q))).trans ?_
      simp only [section18QueriedPoints, section18VertexSlot, Equiv.apply_symm_apply]
      exact geom.reading_consistency f tupleD e_out q
  soundness := by
    intro CB δ hδ hδ1
    exact section18_section9_feeds_soundness_exp input geom tupleD s9 CB hδ hδ1

/-- **Product graph-size bound** (paper step 4): `|A|+|B|+|E| ≤
size_out · size_in`.  The composed size `|A_out|·|A_in| + |B_out|·|B_in| +
|E_out|·|E_in|` is the diagonal of the outer × inner marginal sums
(`section18_diag_le_prod`), each bounded by the outer/inner `output_size_le`. -/
theorem section18_composedGraphSize_le (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (s9 : Section18Section9 input geom tupleD) :
    EdgeReadingLDRC.graphSize (section18ComposedEdgeReadingLDRC input geom tupleD s9)
      ≤ input.outer.params.size * input.inner.params.size := by
  classical
  have := geom.innerPointNonempty
  set Gout := (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph with hGout
  have hInner : Fintype.card input.inner.uniformStructure.A
      + Fintype.card input.inner.uniformStructure.B
      + Fintype.card input.inner.uniformStructure.A * input.inner.params.degLeft
      ≤ input.inner.params.size := by
    have h := input.inner.output_size_le
      (fun _ _ => Classical.arbitrary input.inner.sourceDomain.Point)
    rwa [UniformLeftReaderLDRC.graphSize,
      section18_innerInstanceEdgeCard input
        (fun _ _ => Classical.arbitrary input.inner.sourceDomain.Point)] at h
  have hOuter : Fintype.card Gout.graph.A + Fintype.card Gout.graph.B
      + Fintype.card Gout.graph.Edge ≤ input.outer.params.size := by
    have h := input.outer.output_size_le (geom.outerTuple input tupleD)
    rwa [RightReaderLDRC.graphSize] at h
  have h1 : Fintype.card (section18ComposedEdgeReadingLDRC input geom tupleD s9).graph.A
      = Fintype.card Gout.graph.A * Fintype.card input.inner.uniformStructure.A :=
    Fintype.card_prod _ _
  have h2 : Fintype.card (section18ComposedEdgeReadingLDRC input geom tupleD s9).graph.B
      = Fintype.card Gout.graph.B * Fintype.card input.inner.uniformStructure.B :=
    Fintype.card_prod _ _
  have h3 : Fintype.card (section18ComposedEdgeReadingLDRC input geom tupleD s9).graph.Edge
      = Fintype.card Gout.graph.Edge
          * (Fintype.card input.inner.uniformStructure.A * input.inner.params.degLeft) :=
    section18_composedEdgeCard input geom tupleD
  have hgs : EdgeReadingLDRC.graphSize (section18ComposedEdgeReadingLDRC input geom tupleD s9)
      = Fintype.card Gout.graph.A * Fintype.card input.inner.uniformStructure.A
        + Fintype.card Gout.graph.B * Fintype.card input.inner.uniformStructure.B
        + Fintype.card Gout.graph.Edge
            * (Fintype.card input.inner.uniformStructure.A * input.inner.params.degLeft) := by
    unfold EdgeReadingLDRC.graphSize
    rw [h1, h2, h3]
  rw [hgs]
  exact le_trans (section18_diag_le_prod _ _ _ _ _ _) (Nat.mul_le_mul hOuter hInner)

/-- **Product left-regularity** (paper step 4): the composed left degree
at `⟨a_out, a_in⟩` is `degleft_out · degleft_in`.  Proved via `card_sigmaSubtype_and`:
the Σ-edge fiber splits into qualifying outer out-edges (count `degleft_out`, the
outer left-regularity) times the inner left fiber (count `degleft_in`, the inner
left-regularity `output_leftDegree_eq`). -/
theorem section18_composedLeftDegree (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (a : (section18ComposedGraph input geom tupleD).A) :
    (section18ComposedGraph input geom tupleD).leftDegreeAt a
      = input.outer.params.degLeft * input.inner.params.degLeft := by
  classical
  let : ∀ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
      Fintype (section18InnerInstance input geom tupleD e_out).Edge :=
    fun e_out => (section18InnerInstance input geom tupleD e_out).fintypeEdge
  have hsplit : (section18ComposedGraph input geom tupleD).leftDegreeAt a
      = Fintype.card {e : section18ComposedEdge input geom tupleD //
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1 = a.1 ∧
            (section18InnerInstance input geom tupleD e.1).left e.2 = a.2} := by
    unfold ComposableConstraintGraph.leftDegreeAt
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun e => by
      constructor
      · intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2))
  have hcard := card_sigmaSubtype_and
    (α := (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (β := fun e_out => (section18InnerInstance input geom tupleD e_out).Edge)
    (p := fun e_out =>
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out = a.1)
    (q := fun e_out e_in => (section18InnerInstance input geom tupleD e_out).left e_in = a.2)
  rw [hsplit, hcard]
  have hinner : ∀ e_out, Fintype.card {b : (section18InnerInstance input geom tupleD e_out).Edge //
      (section18InnerInstance input geom tupleD e_out).left b = a.2}
        = input.inner.params.degLeft := fun e_out => input.inner.output_leftDegree_eq _ a.2
  rw [Finset.sum_congr rfl (fun e_out _ => hinner e_out), Finset.sum_const, smul_eq_mul]
  have houter : (Finset.univ.filter (fun e_out =>
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e_out = a.1)).card
        = input.outer.params.degLeft := by
    have h := input.outer.output_leftDegree_eq (geom.outerTuple input tupleD) a.1
    rwa [ComposableConstraintGraph.leftDegreeAt, Fintype.card_subtype] at h
  rw [houter]

/-- **Product right-regularity** (paper step 4): the composed right degree
at `⟨b_out, b_in⟩` is `degright_out · degright_in` — the symmetric counterpart of
`section18_composedLeftDegree`, via `card_sigmaSubtype_and` on `right` with the inner
(`output_rightDegree_eq`) and outer right-regularity. -/
theorem section18_composedRightDegree (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      geom.composedDomain.Point)
    (b : (section18ComposedGraph input geom tupleD).B) :
    (section18ComposedGraph input geom tupleD).rightDegreeAt b
      = input.outer.params.degRight * input.inner.params.degRight := by
  classical
  let : ∀ e_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge,
      Fintype (section18InnerInstance input geom tupleD e_out).Edge :=
    fun e_out => (section18InnerInstance input geom tupleD e_out).fintypeEdge
  have hsplit : (section18ComposedGraph input geom tupleD).rightDegreeAt b
      = Fintype.card {e : section18ComposedEdge input geom tupleD //
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1 = b.1 ∧
            (section18InnerInstance input geom tupleD e.1).right e.2 = b.2} := by
    unfold ComposableConstraintGraph.rightDegreeAt
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun e => by
      constructor
      · intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2))
  have hcard := card_sigmaSubtype_and
    (α := (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Edge)
    (β := fun e_out => (section18InnerInstance input geom tupleD e_out).Edge)
    (p := fun e_out =>
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e_out = b.1)
    (q := fun e_out e_in => (section18InnerInstance input geom tupleD e_out).right e_in = b.2)
  rw [hsplit, hcard]
  have hinner : ∀ e_out, Fintype.card {b' : (section18InnerInstance input geom tupleD e_out).Edge //
      (section18InnerInstance input geom tupleD e_out).right b' = b.2}
        = input.inner.params.degRight := fun e_out => input.inner.output_rightDegree_eq _ b.2
  rw [Finset.sum_congr rfl (fun e_out _ => hinner e_out), Finset.sum_const, smul_eq_mul]
  have houter : (Finset.univ.filter (fun e_out =>
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e_out = b.1)).card
        = input.outer.params.degRight := by
    have h := input.outer.output_rightDegree_eq (geom.outerTuple input tupleD) b.1
    rwa [ComposableConstraintGraph.rightDegreeAt, Fintype.card_subtype] at h
  rw [houter]

/-- The composed structural parameters, set to the product bounds of paper
step 4: `size_out·size_in`, `degLeft_out·block_in`,
`degLeft_out·degLeft_in`, `degRight_out·degRight_in`. -/
def section18ComposedParams (input : Section18CompositionInput) :
    EdgeReaderStructuralParameters where
  size := input.outer.params.size * input.inner.params.size
  block := input.outer.params.degLeft * input.inner.params.block
  degLeft := input.outer.params.degLeft * input.inner.params.degLeft
  degRight := input.outer.params.degRight * input.inner.params.degRight
  size_pos := Nat.mul_pos input.outer.params.size_pos input.inner.params.size_pos
  degLeft_pos := Nat.mul_pos input.outer.params.degLeft_pos input.inner.params.degLeft_pos
  degRight_pos := Nat.mul_pos input.outer.params.degRight_pos input.inner.params.degRight_pos

/--
The composed `EdgeReadingLDRCConstructionAlgorithm`: concrete `source`,
`tupleArity`, `tupleCount`, `params` (product bounds, paper step 4) and
`quality` (`δ_min = lemma181CompositionDeltaMin`, so the output's `deltaMin_eq`
is `rfl`); the per-tuple instance `instanceOf` and its regularity
obligations `output_*` are given by `section18ComposedEdgeReadingLDRC`.
-/
def section18ComposedAlgorithm (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (s9 : ∀ tupleD, Section18Section9 input geom tupleD) :
    EdgeReadingLDRCConstructionAlgorithm where
  sourceDomain := geom.composedDomain
  source := input.outerDiamond
  tupleArity := input.outer.tupleArity
  tupleCount := input.outer.tupleCount
  params := section18ComposedParams input
  quality := section18ComposedQualityExp input
  soundnessConstant :=
    ((2 * geom.innerSoundnessConstant + 2) + 1) +
      input.outer.soundnessConstant * lemma181TargetThresholdScale input.toLemma181Input
  soundnessConstant_pos := by
    have hin : (0 : ℝ) ≤ geom.innerSoundnessConstant := geom.innerSoundnessConstant_nonneg
    have hout : 0 < input.outer.soundnessConstant := input.outer.soundnessConstant_pos
    have hK : 0 < lemma181TargetThresholdScale input.toLemma181Input :=
      lemma181TargetThresholdScale_pos input.toLemma181Input
    have : 0 < input.outer.soundnessConstant * lemma181TargetThresholdScale input.toLemma181Input :=
      mul_pos hout hK
    linarith
  instanceOf := fun tupleD => section18ComposedEdgeReadingLDRC input geom tupleD (s9 tupleD)
  output_quality_eq := fun _ => rfl
  output_size_le := fun tupleD => section18_composedGraphSize_le input geom tupleD (s9 tupleD)
  output_leftDegree_eq := fun tupleD a => section18_composedLeftDegree input geom tupleD a
  output_rightDegree_eq := fun tupleD b => section18_composedRightDegree input geom tupleD b
  output_soundnessConstant_le := by
    intro tupleD
    change
      ((2 * geom.innerSoundnessConstant + 2) + 1) +
          (input.outer.instanceOf (geom.outerTuple input tupleD)).soundnessConstant
            * lemma181TargetThresholdScale input.toLemma181Input ≤
        ((2 * geom.innerSoundnessConstant + 2) + 1) +
          input.outer.soundnessConstant * lemma181TargetThresholdScale input.toLemma181Input
    have hout := input.outer.output_soundnessConstant_le (geom.outerTuple input tupleD)
    have hK : 0 ≤ lemma181TargetThresholdScale input.toLemma181Input :=
      (lemma181TargetThresholdScale_pos input.toLemma181Input).le
    have hmul := mul_le_mul_of_nonneg_right hout hK
    linarith

/-- The concrete §18 output record produced from the geometry and the §9 data.

This is the non-`Prop` version of `lemma181_rmRight_hadamardLeft_composition_of_section9`.
Keeping it as a definition preserves the definitional fact that the composed algorithm's
source domain is `geom.composedDomain`; callers that need only existence can use the theorem
below. -/
def section18CompositionOutputOfSection9
    (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (s9 : ∀ tupleD, Section18Section9 input geom tupleD) :
    Section18CompositionOutput input (lemma181ExplicitExponent input.toLemma181Input) :=
  { algorithm := section18ComposedAlgorithm input geom s9
    exponent_pos := lemma181ExplicitExponent_pos input.toLemma181Input
    source_eq := rfl
    tupleArity_eq := rfl
    tupleCount_eq := rfl
    rightAlphabet_card_eq := by
      intro tuple
      rfl
    size_le := le_refl _
    block_le := le_refl _
    degLeft_le := le_refl _
    degRight_le := le_refl _
    deltaMin_eq := rfl
    listMax_polynomial := section18ComposedListMaxWithTargetsExp_polynomialWitness input }

/--
Lemma 8.9 / Lemma 18.1 of the paper.  The composition of an outer
right-regular RM-RR construction algorithm with an inner right-regular
`RM ⋄ Had`-LR construction algorithm into an edge-reading bipartite LDRC, with
the displayed structural and quality bounds.

The paper states "for a sufficiently small constant `c > 0`"; the formal
statement uses the explicit conservative exponent
`lemma181ExplicitExponent input.toLemma181Input` derived from the polynomial
list-bound witnesses.  The numeric content is forwarded verbatim to the lemmas of
`PCP.MRTwoQuery.LDRC`.  The theorem takes the geometric setup `geom : Section18Geometry input`
and the §9 data `s9 : ∀ tupleD, Section18Section9 …` as inputs.  The version
`lemma181_rmRight_hadamardLeft_composition` (in `PCP.MRTwoQuery.Statements.BalancedProducer`)
takes a `Section18RealizedCompositionInput`, which bundles those data; it does not construct
them from an arbitrary input.  `PCP.MRTwoQuery.Section18.HonestGeometry` gives a concrete toy
instance over `ZMod 29`.
-/
theorem lemma181_rmRight_hadamardLeft_composition_of_section9
    (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (s9 : ∀ tupleD, Section18Section9 input geom tupleD) :
    Nonempty (Section18CompositionOutput input
      (lemma181ExplicitExponent input.toLemma181Input)) :=
  ⟨section18CompositionOutputOfSection9 input geom s9⟩

/-! ### §9.5 `hDeltaMin` threshold chain.

The `|𝕃|`-large Hadamard Tree-Path threshold
`2·(1/|𝕃|)^{1/2^depth} ≤ section18InnerThreshold'(δ)` with `δ := (section18ComposedQuality input).deltaMin`.
Proved here as input-level lemmas over an arbitrary `Section18CompositionInput`, specialized to
explicit shape constants (inner list constant `2`, exponent `7`, depth `2`) and a large-prime floor.
-/

/-- `0 < c ≤ 1` for the explicit Lemma-18.1 exponent. -/
theorem section18ExplicitExponent_le_one (input : Section18CompositionInput) :
    lemma181ExplicitExponent input.toLemma181Input ≤ 1 := by
  have hden1 : (1 : ℝ) ≤ lemma181ExplicitExponentDenominator input.toLemma181Input := by
    have hOuter : 0 ≤ input.toLemma181Input.outer_list_polynomial.exponent :=
      input.toLemma181Input.outer_list_polynomial.exponent_nonneg
    have hInner : 0 ≤ input.toLemma181Input.inner_list_polynomial.exponent :=
      input.toLemma181Input.inner_list_polynomial.exponent_nonneg
    have htail : 0 ≤
        ((2 ^ input.toLemma181Input.outer.params.depth : ℕ) : ℝ) *
          (16 + input.toLemma181Input.inner_list_polynomial.exponent) := by
      positivity
    have hquad : 0 ≤ 2 * input.toLemma181Input.inner_list_polynomial.exponent ^ 2 := by positivity
    have hlin4 : 0 ≤ 4 * input.toLemma181Input.inner_list_polynomial.exponent := by positivity
    unfold lemma181ExplicitExponentDenominator
    nlinarith
  unfold lemma181ExplicitExponent
  rw [div_le_one (lemma181ExplicitExponentDenominator_pos input.toLemma181Input)]
  exact hden1

/-- **Step 2 (deltaMin subfield lower bound).** The composed `δ_min` dominates the last
`max`-component `(1/|outerDiamond|_𝕃)^c` of `lemma181CompositionDeltaMin`. -/
theorem section18_subfieldRpow_le_deltaMin (input : Section18CompositionInput) :
    Real.rpow ((1 : ℝ) / (input.outerDiamond.subfieldCard : ℝ))
        (lemma181ExplicitExponent input.toLemma181Input)
      ≤ (section18ComposedQuality input).deltaMin := by
  show Real.rpow ((1 : ℝ) / (input.toLemma181Input.outerDiamond.subfieldCard : ℝ))
      (lemma181ExplicitExponent input.toLemma181Input)
    ≤ lemma181CompositionDeltaMin input.toLemma181Input
        (lemma181ExplicitExponent input.toLemma181Input)
  unfold lemma181CompositionDeltaMin
  -- Subfield term B8 (last) of `max B1 (max B4 (max B5 (max B6 (max B7 B8))))`.
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  exact le_max_right _ _

/-- **Step 3 (projection-list upper bound).** With the inner list polynomial witness of
constant `cIn`, exponent `eIn`, the global projection-list length is `≤ (1/δ)·cIn·(1/δ²)^eIn + 1`. -/
theorem section18ProjLenBoundGlobal_le_poly (input : Section18CompositionInput) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (section18ProjLenBoundGlobal input δ : ℝ) ≤
      (1 / δ) * (input.inner_list_polynomial.constant *
          Real.rpow (1 / δ ^ (2 : ℕ)) input.inner_list_polynomial.exponent) + 1 := by
  unfold section18ProjLenBoundGlobal
  set X : ℝ := (1 / δ) * input.inner.quality.listMax.bound (δ ^ (2 : ℕ)) with hX
  have hsq0 : 0 < δ ^ (2 : ℕ) := by positivity
  have hsq1 : δ ^ (2 : ℕ) < 1 :=
    (pow_lt_one_iff_of_nonneg (le_of_lt hδ0) (by norm_num)).mpr hδ1
  have hlm : input.inner.quality.listMax.bound (δ ^ (2 : ℕ)) ≤
      input.inner_list_polynomial.constant *
        Real.rpow (PCP.inverseErrorScale (δ ^ (2 : ℕ))) input.inner_list_polynomial.exponent :=
    input.inner_list_polynomial.bound (δ ^ (2 : ℕ)) hsq0 hsq1
  have hscale : PCP.inverseErrorScale (δ ^ (2 : ℕ)) = 1 / δ ^ (2 : ℕ) := rfl
  rw [hscale] at hlm
  have hXle : X ≤ (1 / δ) * (input.inner_list_polynomial.constant *
      Real.rpow (1 / δ ^ (2 : ℕ)) input.inner_list_polynomial.exponent) := by
    rw [hX]
    apply mul_le_mul_of_nonneg_left hlm
    positivity
  have hcdle : (⌈X⌉₊ : ℝ) ≤ X + 1 := le_of_lt (Nat.ceil_lt_add_one (by
    have : 0 ≤ input.inner.quality.listMax.bound (δ ^ (2 : ℕ)) :=
      le_of_lt (input.inner.quality.listMax.positive _ hsq0 hsq1)
    rw [hX]; positivity))
  linarith [hcdle, hXle]

/-- **Step 4 inverse (threshold lower bound).** If the projection-list length `+1` is bounded by `D`,
then `δ/D ≤ section18InnerThreshold' input δ`. -/
theorem section18InnerThreshold'_ge_of_projLen_add_one_le (input : Section18CompositionInput) {δ D : ℝ}
    (hδ0 : 0 < δ)
    (hle : (section18ProjLenBoundGlobal input δ : ℝ) + 1 ≤ D) :
    δ / D ≤ section18InnerThreshold' input δ := by
  unfold section18InnerThreshold'
  have hden : (0 : ℝ) < (section18ProjLenBoundGlobal input δ : ℝ) + 1 := by positivity
  apply div_le_div_of_nonneg_left (le_of_lt hδ0) hden hle

/-- **Step 4 (concrete: `cIn = 2`, `eIn = 7`).** For an input whose inner list polynomial witness has
constant `2` and exponent `7`, the inner threshold dominates `δ^16/4` at any `δ ∈ (0,1)`. -/
theorem section18InnerThreshold'_ge_quarter_pow (input : Section18CompositionInput) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hconst : input.inner_list_polynomial.constant = 2)
    (hexp : input.inner_list_polynomial.exponent = 7) :
    δ ^ (16 : ℕ) / 4 ≤ section18InnerThreshold' input δ := by
  -- Projection-list length `+1 ≤ 4·(1/δ)^15`.
  have hpoly := section18ProjLenBoundGlobal_le_poly input hδ0 hδ1
  rw [hconst, hexp] at hpoly
  -- Rewrite `rpow (1/δ²) 7 = (1/δ)^14`.
  have hrw : Real.rpow (1 / δ ^ (2 : ℕ)) (7 : ℝ) = (1 / δ) ^ (14 : ℕ) := by
    have h1 : (1 / δ ^ (2 : ℕ) : ℝ) = (1 / δ) ^ (2 : ℕ) := by rw [div_pow, one_pow]
    have h2 : Real.rpow ((1 / δ) ^ (2 : ℕ)) (7 : ℝ) = ((1 / δ) ^ (2 : ℕ)) ^ (7 : ℕ) := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num]; exact Real.rpow_natCast _ 7
    rw [h1, h2, ← pow_mul (1 / δ) 2 7]
  rw [hrw] at hpoly
  -- `(1/δ)^14 ≥ 1` (since `0 < δ < 1` so `1/δ ≥ 1`).
  have hinv1 : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hpow14 : (1 : ℝ) ≤ (1 / δ) ^ (14 : ℕ) := one_le_pow₀ hinv1
  have hpow15 : (1 : ℝ) ≤ (1 / δ) ^ (15 : ℕ) := one_le_pow₀ hinv1
  -- `(1/δ)·(2·(1/δ)^14) = 2·(1/δ)^15`.
  have hmul : (1 / δ) * (2 * (1 / δ) ^ (14 : ℕ)) = 2 * (1 / δ) ^ (15 : ℕ) := by
    rw [show (15 : ℕ) = 1 + 14 by norm_num, pow_add, pow_one]; ring
  rw [hmul] at hpoly
  -- Hence projLen `+ 1 ≤ 2·(1/δ)^15 + 1 ≤ 4·(1/δ)^15`.
  have hD : (section18ProjLenBoundGlobal input δ : ℝ) + 1 ≤ 4 * (1 / δ) ^ (15 : ℕ) := by
    nlinarith [hpoly, hpow15]
  have hstep := section18InnerThreshold'_ge_of_projLen_add_one_le input hδ0 hD
  -- `δ / (4·(1/δ)^15) = δ^16/4`.
  have heq : δ / (4 * (1 / δ) ^ (15 : ℕ)) = δ ^ (16 : ℕ) / 4 := by
    rw [show (1 / δ : ℝ) ^ (15 : ℕ) = 1 / δ ^ (15 : ℕ) by rw [div_pow, one_pow]]
    rw [show (16 : ℕ) = 1 + 15 by norm_num, pow_add, pow_one]
    field_simp
  rw [heq] at hstep
  exact hstep

/-- **Step 5 numeric core.**  For a real base `p ≥ 2` with the large-prime floor
`8 ≤ p^{723/3148}`, the target `2·(1/p)^{1/4}` is dominated by `(1/p)^{16/787}/4`. -/
theorem section18_hDeltaMin_numeric_core {p : ℝ} (hp2 : (2 : ℝ) ≤ p)
    (hfloor : (8 : ℝ) ≤ Real.rpow p (723 / 3148)) :
    2 * Real.rpow (1 / p) (1 / 4) ≤ Real.rpow (1 / p) (16 / 787) / 4 := by
  have hp0 : 0 < p := by linarith
  -- Rewrite `(1/p)^a = (p^a)⁻¹`.
  have e1 : Real.rpow (1 / p) (1 / 4) = (Real.rpow p (1 / 4))⁻¹ := by
    rw [one_div p]; exact Real.inv_rpow (le_of_lt hp0) (1 / 4)
  have e2 : Real.rpow (1 / p) (16 / 787) = (Real.rpow p (16 / 787))⁻¹ := by
    rw [one_div p]; exact Real.inv_rpow (le_of_lt hp0) (16 / 787)
  rw [e1, e2]
  set A : ℝ := Real.rpow p (1 / 4) with hA
  set B : ℝ := Real.rpow p (16 / 787) with hB
  have hA0 : 0 < A := Real.rpow_pos_of_pos hp0 _
  have hB0 : 0 < B := Real.rpow_pos_of_pos hp0 _
  -- `A = B · p^{723/3148}` (since `16/787 + 723/3148 = 1/4`); hence `8·B ≤ A`.
  have hAeq : A = B * Real.rpow p (723 / 3148) := by
    have hsplit : Real.rpow p (1 / 4)
        = Real.rpow p (16 / 787) * Real.rpow p (723 / 3148) := by
      have hadd : Real.rpow p (16 / 787 + 723 / 3148)
          = Real.rpow p (16 / 787) * Real.rpow p (723 / 3148) :=
        Real.rpow_add hp0 (16 / 787) (723 / 3148)
      have hexp : (1 / 4 : ℝ) = 16 / 787 + 723 / 3148 := by norm_num
      rw [hexp]; exact hadd
    rw [hA, hB]; exact hsplit
  have hkey : 8 * B ≤ A := by
    rw [hAeq, mul_comm B _]
    exact mul_le_mul_of_nonneg_right hfloor (le_of_lt hB0)
  -- Multiply `2·A⁻¹ ≤ B⁻¹/4` through by `A·B > 0`.
  rw [div_eq_mul_inv, ← sub_nonneg]
  have hAB : 0 < A * B := mul_pos hA0 hB0
  have hexpand : (B⁻¹ * 4⁻¹ - 2 * A⁻¹) * (A * B) = (A - 8 * B) / 4 := by
    field_simp
    ring
  have hnn : 0 ≤ (B⁻¹ * 4⁻¹ - 2 * A⁻¹) * (A * B) := by
    rw [hexpand]; linarith [hkey]
  exact nonneg_of_mul_nonneg_left hnn hAB

/-- **Step 5 prime floor.**  A field cardinality `p ≥ 16384` gives the floor `8 ≤ p^{723/3148}`
required by `section18_hDeltaMin_numeric_core`. -/
theorem section18_hDeltaMin_primeFloor_of {p : ℝ} (hp : (16384 : ℝ) ≤ p) :
    (8 : ℝ) ≤ Real.rpow p (723 / 3148) := by
  show (8 : ℝ) ≤ (p : ℝ) ^ ((723 : ℝ) / 3148)
  -- `p^{723/3148} ≥ 16384^{723/3148}`.
  have hmono : (16384 : ℝ) ^ ((723 : ℝ) / 3148) ≤ (p : ℝ) ^ ((723 : ℝ) / 3148) :=
    Real.rpow_le_rpow (by norm_num) hp (by norm_num)
  -- `16384^{723/3148} = 2^{10122/3148} ≥ 2^3 = 8`.
  have h16384 : (16384 : ℝ) = (2 : ℝ) ^ ((14 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; norm_num
  have hbase : (16384 : ℝ) ^ ((723 : ℝ) / 3148) = (2 : ℝ) ^ ((10122 : ℝ) / 3148) := by
    rw [h16384, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h8 : (8 : ℝ) = (2 : ℝ) ^ ((3 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; norm_num
  have hexp : (2 : ℝ) ^ ((3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((10122 : ℝ) / 3148) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc (8 : ℝ) = (2 : ℝ) ^ ((3 : ℕ) : ℝ) := h8
    _ ≤ (2 : ℝ) ^ ((10122 : ℝ) / 3148) := hexp
    _ = (16384 : ℝ) ^ ((723 : ℝ) / 3148) := hbase.symm
    _ ≤ (p : ℝ) ^ ((723 : ℝ) / 3148) := hmono

/-- `(1/p)^{16/787} ≤ δ^16` from `(1/p)^{1/787} ≤ δ` (raise the nonneg base to the 16th nat power). -/
theorem section18_subfieldRpow16_le_pow {p δ : ℝ} (hp0 : 0 < p)
    (hle : Real.rpow (1 / p) (1 / 787) ≤ δ) :
    Real.rpow (1 / p) (16 / 787) ≤ δ ^ (16 : ℕ) := by
  have hbase0 : 0 ≤ Real.rpow (1 / p) (1 / 787) := le_of_lt (Real.rpow_pos_of_pos (by positivity) _)
  have hrw : Real.rpow (1 / p) (16 / 787) = (Real.rpow (1 / p) (1 / 787)) ^ (16 : ℕ) := by
    have hmul : (1 / p : ℝ) ^ ((1 / 787 : ℝ) * (16 : ℕ))
        = ((1 / p : ℝ) ^ ((1 / 787 : ℝ))) ^ ((16 : ℕ) : ℝ) :=
      Real.rpow_mul (by positivity) (1 / 787) ((16 : ℕ) : ℝ)
    show (1 / p : ℝ) ^ ((16 : ℝ) / 787) = ((1 / p : ℝ) ^ ((1 / 787 : ℝ))) ^ (16 : ℕ)
    rw [show ((16 : ℝ) / 787) = (1 / 787 : ℝ) * ((16 : ℕ) : ℝ) by norm_num, hmul,
      Real.rpow_natCast]
  rw [hrw]
  exact pow_le_pow_left₀ hbase0 hle 16

/-- **§9.5 `hDeltaMin`, input-level.**  For a §18 composition input whose
outer depth is `2`, inner list polynomial witness is `(constant 2, exponent 7)`, explicit exponent
is `1/787`, and whose `outerDiamond` subfield card `p` satisfies the large-prime floor `p ≥ 16384`,
the `|𝕃|`-large Hadamard Tree-Path threshold holds. -/
theorem section18_hDeltaMin_of (input : Section18CompositionInput)
    (hdepth : input.outer.params.depth = 2)
    (hconst : input.inner_list_polynomial.constant = 2)
    (hexp : input.inner_list_polynomial.exponent = 7)
    (hc : lemma181ExplicitExponent input.toLemma181Input = 1 / 787)
    (hfloor : (16384 : ℝ) ≤ (input.outerDiamond.subfieldCard : ℝ)) :
    2 * Real.rpow (1 / (input.outerDiamond.subfieldCard : ℝ))
        (1 / ((2 ^ input.outer.params.depth : ℕ) : ℝ))
      ≤ section18InnerThreshold' input (section18ComposedQuality input).deltaMin := by
  set p : ℝ := (input.outerDiamond.subfieldCard : ℝ) with hp
  set δ : ℝ := (section18ComposedQuality input).deltaMin with hδ
  have hp0 : 0 < p := by linarith
  have hδ0 : 0 < δ := (section18ComposedQuality input).deltaMin_pos
  have hδ1 : δ < 1 := (section18ComposedQuality input).deltaMin_lt_one
  -- `(1/p)^{1/787} ≤ δ`.
  have hstep2 : Real.rpow (1 / p) (1 / 787) ≤ δ := by
    have h := section18_subfieldRpow_le_deltaMin input
    rw [hc] at h
    exact h
  -- `δ^16/4 ≤ threshold`.
  have hstep4 : δ ^ (16 : ℕ) / 4 ≤ section18InnerThreshold' input δ :=
    section18InnerThreshold'_ge_quarter_pow input hδ0 hδ1 hconst hexp
  -- `(1/p)^{16/787} ≤ δ^16`.
  have hpow16 : Real.rpow (1 / p) (16 / 787) ≤ δ ^ (16 : ℕ) :=
    section18_subfieldRpow16_le_pow hp0 hstep2
  -- `2·(1/p)^{1/4} ≤ (1/p)^{16/787}/4`.
  have hfloorR : (8 : ℝ) ≤ Real.rpow p (723 / 3148) :=
    section18_hDeltaMin_primeFloor_of hfloor
  have hp2 : (2 : ℝ) ≤ p := by linarith
  have hnum : 2 * Real.rpow (1 / p) (1 / 4) ≤ Real.rpow (1 / p) (16 / 787) / 4 :=
    section18_hDeltaMin_numeric_core hp2 hfloorR
  -- depth = 2 ⟹ `1/2^depth = 1/4`.
  have hdepth4 : (1 / ((2 ^ input.outer.params.depth : ℕ) : ℝ)) = (1 / 4 : ℝ) := by
    rw [hdepth]; norm_num
  rw [hdepth4]
  -- chain: `2(1/p)^{1/4} ≤ (1/p)^{16/787}/4 ≤ δ^16/4 ≤ threshold`.
  calc 2 * Real.rpow (1 / p) (1 / 4)
      ≤ Real.rpow (1 / p) (16 / 787) / 4 := hnum
    _ ≤ δ ^ (16 : ℕ) / 4 := by gcongr
    _ ≤ section18InnerThreshold' input δ := hstep4

end

end
end PCP.MRTwoQuery
