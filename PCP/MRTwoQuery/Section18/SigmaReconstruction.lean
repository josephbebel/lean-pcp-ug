import PCP.MRTwoQuery.Section18

/-!
# The §17/§18 σ-reconstruction

Constructs the outer-target σ family `CAoutOf` of the proof of Lemma 18.1 of Moshkovitz–Raz,
"Two Query PCP with Sub-Constant Error" (§18.1, Propositions 18.2–18.4), from the Tree-Path
extraction (Proposition 17.2), and derives the outer-target satisfaction statements
`Section18OuterTargetSat'`, `Section18OuterTargetSatRestated` and
`Section18OuterTargetSatWithUnexplained`.

`section18_satisfactionStep` produces a `List NodeAssignment` (`Node → 𝔽`) and a
probabilistic bound (`unexplainedAcceptProbability T P assignments < δ_T`), whereas the
outer-target statements need a deterministic
`∃ CAoutOf, ∀ e i0 fin, … → SatisfiesEdgeUnder (CAoutOf i0) …`.

`SatisfiesEdgeUnder` unfolds to `sat ∧ proj = CBout`:
  * the `sat` half is `reconstruct_sat`;
  * the `proj = CBout` half is the §17 probabilistic-to-deterministic step (proof of
    Proposition 18.4) and needs the antecedent `fin ∈ section18ProjList`, which is why
    `Section18OuterTargetSatRestated` has it as a hypothesis.

The statements here take two inputs:
  * `SigmaReconstructionDatum` (`reconstruct` / `reconstruct_sat`): the soundness-direction
    σ-construction (Proposition 18.4(a)), the counterpart of the completeness-direction
    `satisfaction_consistency`;
  * `SigmaPerEdgeProj2` (or its variants): the per-explained-edge `proj = CBout` guarantee
    obtained from the probabilistic extraction.

The last section gives the reconstruction on the function-space alphabet
`Σ_A = Ω → 𝒟̃_dec` (via `leafProj`), in which the projection half is a lookup.
-/

namespace PCP.MRTwoQuery
section

noncomputable section



variable (input : Section18CompositionInput) (geom : Section18Geometry input)
variable (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
  geom.composedDomain.Point)
variable (K V : Type) [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)]

/-- The outer-left σ assignment type the reconstruction targets (the codomain of
`CAoutOf i0`). -/
abbrev OuterLeftSigma : Type :=
  (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
    (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded

/-- The per-`a_out` tree-path node-assignment type (`σ_{j,ι} : Node → 𝔽` in the proof of
Proposition 18.4).  This is `(input.hadamardGameAt … K V).NodeAssignment` (defeq: `hadamardGameAt`
unfolds to `hadamardTreePathGame (treeShape …) K V`, whose `Node = (treeShape …).Node`
and `Range = V →ₗ[K] K = 𝔽`). -/
abbrev OuterTreeNodeAssignment
    (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) : Type :=
  (input.outerTree.treeShape (geom.outerTuple input tupleD) a_out).Node → (V →ₗ[K] K)

/--
**The soundness-direction σ-reconstruction datum.**

In the proof of Proposition 18.4, each Tree-Path node assignment `σ_{j,ι} : Node → 𝔽` induces,
per outer left vertex `a_out`, an outer-left assignment `σ_{a_out,j,ι} : Ω_out → 𝒟₁◇_dec`,
identified with an outer-source decoded assignment, i.e. an element of
`outer.SigmaA.Decoded`.

`Section18Geometry` contains only the completeness direction `satisfaction_consistency`
(`Decoded → nodeVal`).  This structure is the soundness direction (`nodeVal → Decoded`): a
reconstruction map whose outputs satisfy the outer constraint at `a_out`. -/
structure SigmaReconstructionDatum where
  /-- The reconstruction map (proof of Proposition 18.4). -/
  reconstruct :
    (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded
  /-- **The reconstructed σ satisfies `a_out`** (Prop 18.4(a)). -/
  reconstruct_sat :
    ∀ (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
      (na : OuterTreeNodeAssignment input geom tupleD K V a_out),
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.sat a_out
        (reconstruct a_out na)

variable {input geom tupleD K V}

/--
**The reconstruction map** `CAoutOf : ℕ → OuterLeftSigma`.

Given a per-`a_out` family of node assignments `na i0 a_out` (the Tree-Path output run
per `a_out`, indexed by the soundness index `i0`), reconstruct each index to an
outer-left σ assignment by `datum.reconstruct` pointwise. -/
def sigmaReconstructCAoutOf (datum : SigmaReconstructionDatum input geom tupleD K V)
    (na : ℕ → (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out) :
    ℕ → OuterLeftSigma input geom tupleD :=
  fun i0 a_out => datum.reconstruct a_out (na i0 a_out)

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] in
/-- The reconstructed `CAoutOf i0` satisfies every outer left vertex (Prop 18.4(a)),
pointwise from `reconstruct_sat`. -/
theorem sigmaReconstructCAoutOf_sat (datum : SigmaReconstructionDatum input geom tupleD K V)
    (na : ℕ → (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out)
    (i0 : ℕ)
    (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) :
    (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.sat a_out
      (sigmaReconstructCAoutOf datum na i0 a_out) :=
  datum.reconstruct_sat a_out (na i0 a_out)

/-- **The outer-target satisfaction statement with the list antecedent** (proof of
Lemma 18.1): the proposition that for every default message `dflt` there is a family
`CAoutOf : ℕ → OuterLeftSigma` such that, whenever `fin ∈ section18ProjList` (at the cover
threshold `δ`), the inner edge `e.2` reads `fin`, and `fin` is the `i0`-th inner message
`section18InnerMsgAt … i0` (at the inner threshold `δin`), the outer edge `e.1` is satisfied by
`CAoutOf i0` and `section18CBoutAt … i0`.  Without the antecedent `fin ∈ section18ProjList` the
statement, quantified over all edges, is false. -/
def Section18OuterTargetSatRestated
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    {δin : ℝ} : Prop :=
  ∀ (dflt : input.inner.sourceDomain.Decoded),
    ∃ CAoutOf : ℕ → OuterLeftSigma input geom tupleD,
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

/-- The per-edge projection guarantee: the proposition that, under the same hypotheses as
`Section18OuterTargetSatRestated` (`fin ∈ section18ProjList` at the cover threshold `δ`, the
inner read, and `fin = section18InnerMsgAt … i0` at the inner threshold `δin`), the outer
projection of `sigmaReconstructCAoutOf datum na i0` at `left e.1` and `label e.1` equals
`section18CBoutAt … i0 (right e.1)`. -/
def SigmaPerEdgeProj2 (datum : SigmaReconstructionDatum input geom tupleD K V)
    (na : ℕ → (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (dflt : input.inner.sourceDomain.Decoded) {δ : ℝ}
    (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) {δin : ℝ} : Prop :=
  ∀ (e : section18ComposedEdge input geom tupleD) (i0 : ℕ)
    (fin : input.inner.sourceDomain.Decoded),
    fin ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
    (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin →
    fin = section18InnerMsgAt input geom tupleD dflt CB (δ := δin)
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) i0 →
    (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.proj
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)
        (sigmaReconstructCAoutOf datum na i0
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1))
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e.1)
      = section18CBoutAt input geom tupleD dflt CB (δ := δin) i0
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1)

/-- **The per-message projection core** (proof of Proposition 18.4): the soundness-direction
projection consistency of the σ-reconstruction, `proj(left, reconstruct(na i0), label) =
innerMsgToOuterTarget fin` for an explained inner-read message `fin`.  Per-message and
threshold-free; the `proj` counterpart of `reconstruct_sat`.  It holds for the §17-extracted
`na`, not for arbitrary `na`. -/
def SigmaReconProjCore (datum : SigmaReconstructionDatum input geom tupleD K V)
    (na : ℕ → (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) : Prop :=
  ∀ (e : section18ComposedEdge input geom tupleD) (i0 : ℕ)
    (fin : input.inner.sourceDomain.Decoded),
    fin ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
    (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin →
    (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.proj
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)
        (sigmaReconstructCAoutOf datum na i0
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1))
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e.1)
      = geom.innerMsgToOuterTarget fin

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] in
/-- **The two-list / `CBout` fold.**  `SigmaPerEdgeProj2`
follows from the per-message core by folding the b-side coincidence `fin = section18InnerMsgAt
… i0` through the defeq `section18CBoutAt … i0 b = innerMsgToOuterTarget (section18InnerMsgAt
… b i0)`, so `SigmaReconProjCore` is the only remaining input. -/
theorem sigmaPerEdgeProj2_of_core
    (datum : SigmaReconstructionDatum input geom tupleD K V)
    (na : ℕ → (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (dflt : input.inner.sourceDomain.Decoded) {δ : ℝ}
    (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) {δin : ℝ}
    (hcore : SigmaReconProjCore (input := input) (geom := geom) (tupleD := tupleD)
      (K := K) (V := V) datum na CB CA hδ hδ1) :
    SigmaPerEdgeProj2 (input := input) (geom := geom) (tupleD := tupleD)
      (K := K) (V := V) datum na CB CA dflt hδ hδ1 (δin := δin) := by
  intro e i0 fin hmem hReads hEq
  rw [hcore e i0 fin hmem hReads, hEq]
  rfl

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] in
/-- `Section18OuterTargetSatRestated` follows from the reconstruction datum and the
per-edge projection guarantee `SigmaPerEdgeProj2`. -/
theorem sigma_outerTargetSatRestated
    (datum : SigmaReconstructionDatum input geom tupleD K V)
    (na : ℕ → (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) {δin : ℝ}
    (hproj : ∀ dflt, SigmaPerEdgeProj2 (input := input) (geom := geom) (tupleD := tupleD)
      (K := K) (V := V) datum na CB CA dflt hδ hδ1 (δin := δin)) :
    Section18OuterTargetSatRestated (input := input) (geom := geom) (tupleD := tupleD)
      CB CA hδ hδ1 (δin := δin) := by
  classical
  intro dflt
  refine ⟨sigmaReconstructCAoutOf datum na, ?_⟩
  intro e i0 fin hmem hReads hEq
  exact ⟨sigmaReconstructCAoutOf_sat datum na i0 _, hproj dflt e i0 fin hmem hReads hEq⟩

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] in
/--
The σ-reconstruction in the form used by `Section18Section9`.

`Section18OuterTargetSat'` carries the projection-list membership
premise and the read-message equality
`fin = section18InnerMsgAt ... i0`.  Thus the abstract reconstruction datum plus the
per-edge projection theorem `SigmaPerEdgeProj2` directly supply the target-outer
assignment family required by the Section 18 soundness proof: the sat half comes from
`SigmaReconstructionDatum.reconstruct_sat`, while the projection half is precisely
`SigmaPerEdgeProj2`.
-/
theorem sigma_outerTargetSat'
    (datum : SigmaReconstructionDatum input geom tupleD K V)
    (na : ℕ → (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) {δin : ℝ}
    (hproj : ∀ (CA : (section18ComposedGraph input geom tupleD).A →
          (section18ComposedSigmaA input).Decoded)
        (dflt : input.inner.sourceDomain.Decoded),
      SigmaPerEdgeProj2 (input := input) (geom := geom) (tupleD := tupleD)
        (K := K) (V := V) datum na CB CA dflt hδ hδ1 (δin := δin)) :
    Section18OuterTargetSat' input geom tupleD CB hδ hδ1 (δin := δin) := by
  intro CA dflt
  exact
    (sigma_outerTargetSatRestated (input := input) (geom := geom) (tupleD := tupleD)
      (K := K) (V := V) datum na CB CA hδ hδ1
      (δin := δin) (fun dflt' => hproj CA dflt')) dflt

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] in
/--
Projection-core variant of `sigma_outerTargetSat'`.

This is useful when a construction has already proved the per-message projection core
`SigmaReconProjCore`; the only extra work is the definitional fold from
`section18CBoutAt` through the equality
`fin = section18InnerMsgAt ... i0`, discharged by `sigmaPerEdgeProj2_of_core`.
-/
theorem sigma_outerTargetSat'_of_core
    (datum : SigmaReconstructionDatum input geom tupleD K V)
    (na : ℕ → (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) {δin : ℝ}
    (hcore : ∀ CA : (section18ComposedGraph input geom tupleD).A →
          (section18ComposedSigmaA input).Decoded,
      SigmaReconProjCore (input := input) (geom := geom) (tupleD := tupleD)
        (K := K) (V := V) datum na CB CA hδ hδ1) :
    Section18OuterTargetSat' input geom tupleD CB hδ hδ1 (δin := δin) := by
  refine sigma_outerTargetSat' (input := input) (geom := geom) (tupleD := tupleD)
    (K := K) (V := V) datum na CB hδ hδ1 (δin := δin) ?_
  intro CA dflt
  exact
    sigmaPerEdgeProj2_of_core (input := input) (geom := geom) (tupleD := tupleD)
      (K := K) (V := V) datum na CB CA dflt hδ hδ1
      (δin := δin) (hcore CA)

/-- **The per-edge proj guarantee with a bounded Tree-Path unexplained event**
(proof of Proposition 18.4 and Prop 18.4(b)).  Outside the bad event `targetUnexplained`, an
explained read edge has some bounded target index `j0 ∈ [l_in^*]` whose reconstructed outer
assignment projects to `section18CBoutAt … i0`.  The two-index analogue of
`SigmaPerEdgeProj2`: `CAoutOf` is indexed by the target index `j0`, `CBoutAt` by the inner
index `i0`. -/
def SigmaPerEdgeProjWithUnexplained (datum : SigmaReconstructionDatum input geom tupleD K V)
    (na : ℕ → (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (dflt : input.inner.sourceDomain.Decoded) {δ : ℝ}
    (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) {δin : ℝ}
    (targetUnexplained : section18ComposedEdge input geom tupleD → Prop) : Prop :=
  ∀ (e : section18ComposedEdge input geom tupleD) (i0 : ℕ)
    (fin : input.inner.sourceDomain.Decoded),
    fin ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
    (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin →
    fin = section18InnerMsgAt input geom tupleD dflt CB (δ := δin)
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) i0 →
    (section18InnerGeneric input
        (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 →
    ¬ targetUnexplained e →
    ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.proj
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)
          (sigmaReconstructCAoutOf datum na j0
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1))
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e.1)
        = section18CBoutAt input geom tupleD dflt CB (δ := δin) i0
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1)

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] in
/--
**The two-index outer-target satisfaction** (proof of Lemma 18.1, Prop 18.4).

Reduces `Section18OuterTargetSatWithUnexplained` to: a σ-reconstruction datum, a per-`(CA,
dflt)` node-assignment family `na`, a per-`(CA, dflt)` Tree-Path unexplained event with
probability `≤ δ`, and the per-edge two-index projection guarantee
`SigmaPerEdgeProjWithUnexplained`.  The `sat` half comes from
`SigmaReconstructionDatum.reconstruct_sat`; the `proj` half and the bounded `j0` come from
the projection guarantee; the event bound is a hypothesis. -/
theorem sigma_outerTargetSatWithUnexplained
    (datum : SigmaReconstructionDatum input geom tupleD K V)
    (na :
      ((section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded) →
      input.inner.sourceDomain.Decoded →
      ℕ → (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) {δin : ℝ}
    (targetUnexplained :
      ((section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded) →
      input.inner.sourceDomain.Decoded →
      section18ComposedEdge input geom tupleD → Prop)
    (hbound : ∀ (CA : (section18ComposedGraph input geom tupleD).A →
          (section18ComposedSigmaA input).Decoded)
        (dflt : input.inner.sourceDomain.Decoded),
      @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
          (section18ComposedGraph input geom tupleD).fintypeEdge
          (targetUnexplained CA dflt) ≤ δ)
    (hproj : ∀ (CA : (section18ComposedGraph input geom tupleD).A →
          (section18ComposedSigmaA input).Decoded)
        (dflt : input.inner.sourceDomain.Decoded),
      SigmaPerEdgeProjWithUnexplained (input := input) (geom := geom) (tupleD := tupleD)
        (K := K) (V := V) datum (na CA dflt) CB CA dflt hδ hδ1 (δin := δin)
        (targetUnexplained CA dflt)) :
    Section18OuterTargetSatWithUnexplained input geom tupleD CB hδ hδ1 (δin := δin) := by
  intro CA dflt
  refine ⟨sigmaReconstructCAoutOf datum (na CA dflt), targetUnexplained CA dflt,
    hbound CA dflt, ?_⟩
  intro e i0 fin _hSatComposed hmem hReads hEq hInnerSat hNot
  obtain ⟨j0, hj0, hprojeq⟩ := hproj CA dflt e i0 fin hmem hReads hEq hInnerSat hNot
  exact ⟨j0, hj0, sigmaReconstructCAoutOf_sat datum (na CA dflt) j0 _, hprojeq⟩

/-- **The explained-only two-index projection core** (proof of Proposition 18.4): outside the
Tree-Path unexplained event, an explained read edge has a bounded target index `j0` whose
reconstructed outer assignment projects to `innerMsgToOuterTarget fin` itself (threshold-free;
the `section18CBoutAt … i0` fold is handled by `sigmaPerEdgeProjWithUnexplained_of_core`).  This
is the projection content of the σ-reconstruction, with the inner-message index `i0`
and threshold bookkeeping abstracted away. -/
def SigmaReconProjCoreWithUnexplained (datum : SigmaReconstructionDatum input geom tupleD K V)
    (na : ℕ → (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1)
    (targetUnexplained : section18ComposedEdge input geom tupleD → Prop) : Prop :=
  ∀ (e : section18ComposedEdge input geom tupleD)
    (fin : input.inner.sourceDomain.Decoded),
    fin ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
    (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin →
    (section18InnerGeneric input
        (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
        (section18InducedInnerCA input geom tupleD e.1 CA)
        (section18InducedInnerCB input geom tupleD e.1 CB) e.2 →
    ¬ targetUnexplained e →
    ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.proj
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)
          (sigmaReconstructCAoutOf datum na j0
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1))
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e.1)
        = geom.innerMsgToOuterTarget fin

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] in
/-- **The two-index `CBout` fold.**  `SigmaPerEdgeProjWithUnexplained` follows from the
explained-only core by folding the read-message coincidence `fin = section18InnerMsgAt … i0`
through the definitional equation
`section18CBoutAt … i0 b = innerMsgToOuterTarget (section18InnerMsgAt … b i0)`: the two-index
analogue of `sigmaPerEdgeProj2_of_core`. -/
theorem sigmaPerEdgeProjWithUnexplained_of_core
    (datum : SigmaReconstructionDatum input geom tupleD K V)
    (na : ℕ → (a_out : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      OuterTreeNodeAssignment input geom tupleD K V a_out)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (dflt : input.inner.sourceDomain.Decoded) {δ : ℝ}
    (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) {δin : ℝ}
    (targetUnexplained : section18ComposedEdge input geom tupleD → Prop)
    (hcore : SigmaReconProjCoreWithUnexplained (input := input) (geom := geom) (tupleD := tupleD)
      (K := K) (V := V) datum na CB CA hδ hδ1 targetUnexplained) :
    SigmaPerEdgeProjWithUnexplained (input := input) (geom := geom) (tupleD := tupleD)
      (K := K) (V := V) datum na CB CA dflt hδ hδ1 (δin := δin) targetUnexplained := by
  intro e i0 fin hmem hReads hEq hInnerSat hNot
  obtain ⟨j0, hj0, hproj⟩ := hcore e fin hmem hReads hInnerSat hNot
  refine ⟨j0, hj0, ?_⟩
  simp only [section18CBoutAt]
  rw [hproj, hEq]

/-! ## The function-space (`leafProj`) σ-reconstruction (Prop 18.4) -/

/-- The function-space outer assignment realizing a per-label outer-target message family `g`
(`Σ_A = Ω → 𝒟̃_dec`, Definition 7.5), via the surjectivity law `hsurj`.  Its
Def-7.5(3) leaf projection is `g` (`leafProjReconstruct_proj`). -/
noncomputable def leafProjReconstruct
    (hsurj : RMRRTreeReaderLeafProjSurjective input.outer input.outerTree)
    (a : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
    (g : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Omega →
      input.outer.targetDomain.Decoded) :
    (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded :=
  (hsurj (geom.outerTuple input tupleD) a g).choose

theorem leafProjReconstruct_proj
    (hsurj : RMRRTreeReaderLeafProjSurjective input.outer input.outerTree)
    (a : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
    (g : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Omega →
      input.outer.targetDomain.Decoded)
    (ξ : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Omega) :
    input.outerTree.leafProj (geom.outerTuple input tupleD) a
        (leafProjReconstruct (input := input) (geom := geom) (tupleD := tupleD) hsurj a g) ξ = g ξ :=
  (hsurj (geom.outerTuple input tupleD) a g).choose_spec ξ

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] in
/-- `leafEvalOf` of the `leafProj`-reconstructed `σ` at an image leaf equals the value read off
`g` at the ancestor point, by `GraphLabelEvalLaw` ∘ `proj_eq_leaf` ∘
`leafProjReconstruct_proj`.  This reduces a tree-consistency obligation for the reconstructed σ
to a per-label property of `g` (on the image of `omegaToLeaf ∘ readerOmega`). -/
theorem leafProjReconstruct_leafEvalOf
    (hLaw : RMRRTreeReaderGraphLabelEvalLaw input.outer input.outerTree)
    (hsurj : RMRRTreeReaderLeafProjSurjective input.outer input.outerTree)
    (a : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A)
    (g : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Omega →
      input.outer.targetDomain.Decoded)
    (ω : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Omega)
    (h : Fin input.outer.params.depth) :
    input.outerTree.leafEvalOf (geom.outerTuple input tupleD) a
        (leafProjReconstruct (input := input) (geom := geom) (tupleD := tupleD) hsurj a g)
        (input.outerTree.omegaToLeaf (geom.outerTuple input tupleD) a
          (input.outerTree.readerOmega (geom.outerTuple input tupleD) ω))
        ⟨h.1, by rw [input.outerTree.treeShape_depth_eq]; exact h.2⟩
      = (g ω).1
          (input.outerTree.pointSpec (geom.outerTuple input tupleD) a
            (input.outerTree.omegaToLeaf (geom.outerTuple input tupleD) a
              (input.outerTree.readerOmega (geom.outerTuple input tupleD) ω)) h) := by
  rw [← hLaw (geom.outerTuple input tupleD) a
        (leafProjReconstruct (input := input) (geom := geom) (tupleD := tupleD) hsurj a g) ω h,
      input.outerTree.proj_eq_leaf,
      leafProjReconstruct_proj (input := input) (geom := geom) (tupleD := tupleD) hsurj a g ω]

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] in
/--
**The function-space per-edge projection chain** (proof of Proposition 18.4).
On an explained edge outside the bad event, the property `hbranch` of `gFam` at the explained
index gives the per-edge `hproj` obligation, by rewriting with `proj_eq_leaf`,
`leafProjReconstruct_proj`, `hbr` and `hEq` and the definitional unfolding of
`section18CBoutAt`.  The mathematical content is in `hbranch`. -/
theorem hproj_ofLeafProj_explainedBranch
    (hsurj : RMRRTreeReaderLeafProjSurjective input.outer input.outerTree)
    (gFam :
      ((section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded) →
      input.inner.sourceDomain.Decoded → ℕ →
      (a : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Omega →
      input.outer.targetDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} {δin : ℝ}
    (CA : (section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded)
    (dflt : input.inner.sourceDomain.Decoded)
    (e : section18ComposedEdge input geom tupleD) (i0 : ℕ)
    (fin : input.inner.sourceDomain.Decoded)
    (hEq : fin = section18InnerMsgAt input geom tupleD dflt CB (δ := δin)
        ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) i0)
    (hbranch : ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
        gFam CA dflt j0
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e.1)
          = geom.innerMsgToOuterTarget fin) :
    ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.proj
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)
          (leafProjReconstruct (input := input) (geom := geom) (tupleD := tupleD) hsurj
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)
            (gFam CA dflt j0
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)))
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e.1)
        = section18CBoutAt input geom tupleD dflt CB (δ := δin) i0
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) := by
  obtain ⟨j0, hj0, hbr⟩ := hbranch
  refine ⟨j0, hj0, ?_⟩
  rw [input.outerTree.proj_eq_leaf, leafProjReconstruct_proj, hbr, hEq]
  rfl

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] in
/--
**The function-space outer-target satisfaction** (proof of Proposition 18.4).
`Σ_A` is the function space `Ω → 𝒟̃_dec`, so `CAoutOf j0` is the per-label
case-split message family `gFam … j0` realized by `leafProjReconstruct`.  Its sat half is the
hypothesis `hsat` (the leaf messages are tree-consistent with a common node table), and its
proj half is the function-space lookup `proj a σ ξ = g ξ` (`leafProjReconstruct_proj` and
`proj_eq_leaf`) combined with the per-edge `hproj` (on an explained edge outside the bad event,
`gFam … (label) = innerMsgToOuterTarget fin`).  The node-table datum
`SigmaReconstructionDatum` is not used. -/
theorem sigma_outerTargetSatWithUnexplained_ofLeafProj
    (hsurj : RMRRTreeReaderLeafProjSurjective input.outer input.outerTree)
    (gFam :
      ((section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded) →
      input.inner.sourceDomain.Decoded →
      ℕ → (a : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Omega →
      input.outer.targetDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) {δin : ℝ}
    (hsat : ∀ (CA : (section18ComposedGraph input geom tupleD).A →
          (section18ComposedSigmaA input).Decoded)
        (dflt : input.inner.sourceDomain.Decoded) (j0 : ℕ)
        (a : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A),
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.sat a
        (leafProjReconstruct (input := input) (geom := geom) (tupleD := tupleD) hsurj a
          (gFam CA dflt j0 a)))
    (targetUnexplained :
      ((section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded) →
      input.inner.sourceDomain.Decoded →
      section18ComposedEdge input geom tupleD → Prop)
    (hbound : ∀ (CA : (section18ComposedGraph input geom tupleD).A →
          (section18ComposedSigmaA input).Decoded)
        (dflt : input.inner.sourceDomain.Decoded),
      @Probability.eventProb (section18ComposedGraph input geom tupleD).Edge
          (section18ComposedGraph input geom tupleD).fintypeEdge
          (targetUnexplained CA dflt) ≤ δ)
    (hproj : ∀ (CA : (section18ComposedGraph input geom tupleD).A →
          (section18ComposedSigmaA input).Decoded)
        (dflt : input.inner.sourceDomain.Decoded)
        (e : section18ComposedEdge input geom tupleD) (i0 : ℕ)
        (fin : input.inner.sourceDomain.Decoded),
        (section18ComposedGraph input geom tupleD).SatisfiesEdgeUnder CA CB e →
        fin ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin →
        fin = section18InnerMsgAt input geom tupleD dflt CB (δ := δin)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) i0 →
        (section18InnerGeneric input
            (section18FiberTuple input geom tupleD e.1)).evalGraph.SatisfiesEdgeUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 →
        ¬ targetUnexplained CA dflt e →
        ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
          (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.proj
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)
              (leafProjReconstruct (input := input) (geom := geom) (tupleD := tupleD) hsurj
                ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)
                (gFam CA dflt j0
                  ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)))
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e.1)
            = section18CBoutAt input geom tupleD dflt CB (δ := δin) i0
                ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1)) :
    Section18OuterTargetSatWithUnexplained input geom tupleD CB hδ hδ1 (δin := δin) := by
  intro CA dflt
  refine ⟨fun j0 a => leafProjReconstruct (input := input) (geom := geom) (tupleD := tupleD)
      hsurj a (gFam CA dflt j0 a), targetUnexplained CA dflt, hbound CA dflt, ?_⟩
  intro e i0 fin hSatComposed hmem hReads hEq hInnerSat hNot
  obtain ⟨j0, hj0, hproje⟩ := hproj CA dflt e i0 fin hSatComposed hmem hReads hEq hInnerSat hNot
  exact ⟨j0, hj0, hsat CA dflt j0 _, hproje⟩

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] in
/--
**The function-space `Section18OuterTargetSat'` without the unexplained event** (proof of
Proposition 18.4).

This is the `Section18OuterTargetSat'` analogue of
`sigma_outerTargetSatWithUnexplained_ofLeafProj`: the target alphabet `Σ_A` is the function
space `Ω → 𝒟̃_dec`, `CAoutOf i0` is the per-label message family `gFam … i0` realized by
`leafProjReconstruct`, the `sat` half is `hsat`, and the `proj` half is `proj a σ ξ = g ξ`
combined with the per-edge `hproj` (the identity `gFam … (label) = innerMsgToOuterTarget fin`
at the explained index, under `hEq`).  Unlike the `WithUnexplained` form there is no bad event:
`CAoutOf` is indexed directly by the inner right-message index `i0` (the §15 read-message
index), and the conclusion is `SatisfiesEdgeUnder (CAoutOf i0) (CBoutAt i0)` for each edge
satisfying the hypotheses.  The proof unfolds
`section18CBoutAt … i0 (right e) = innerMsgToOuterTarget (section18InnerMsgAt … (right e) i0)`
(by `rfl`) and uses `hEq`. -/
theorem sigma_outerTargetSat'_ofLeafProj
    (hsurj : RMRRTreeReaderLeafProjSurjective input.outer input.outerTree)
    (gFam :
      ((section18ComposedGraph input geom tupleD).A → (section18ComposedSigmaA input).Decoded) →
      input.inner.sourceDomain.Decoded →
      ℕ → (a : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A) →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.Omega →
      input.outer.targetDomain.Decoded)
    (CB : (section18ComposedGraph input geom tupleD).B →
      input.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality input).deltaMin ≤ δ) (hδ1 : δ < 1) {δin : ℝ}
    (hsat : ∀ (CA : (section18ComposedGraph input geom tupleD).A →
          (section18ComposedSigmaA input).Decoded)
        (dflt : input.inner.sourceDomain.Decoded) (i0 : ℕ)
        (a : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A),
      (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.sat a
        (leafProjReconstruct (input := input) (geom := geom) (tupleD := tupleD) hsurj a
          (gFam CA dflt i0 a)))
    (hproj : ∀ (CA : (section18ComposedGraph input geom tupleD).A →
          (section18ComposedSigmaA input).Decoded)
        (dflt : input.inner.sourceDomain.Decoded)
        (e : section18ComposedEdge input geom tupleD) (i0 : ℕ)
        (fin : input.inner.sourceDomain.Decoded),
        fin ∈ section18ProjList input geom tupleD CA hδ hδ1 e.1 →
        (section18InnerGeneric input (section18FiberTuple input geom tupleD e.1)).evalGraph.ReadsUnder
            (section18InducedInnerCA input geom tupleD e.1 CA)
            (section18InducedInnerCB input geom tupleD e.1 CB) e.2 fin →
        fin = section18InnerMsgAt input geom tupleD dflt CB (δ := δin)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) i0 →
        gFam CA dflt i0
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.left e.1)
            ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.label e.1)
          = geom.innerMsgToOuterTarget fin) :
    Section18OuterTargetSat' input geom tupleD CB hδ hδ1 (δin := δin) := by
  intro CA dflt
  refine ⟨fun i0 a => leafProjReconstruct (input := input) (geom := geom) (tupleD := tupleD)
      hsurj a (gFam CA dflt i0 a), ?_⟩
  intro e i0 fin hmem hReads hEq
  refine ⟨hsat CA dflt i0 _, ?_⟩
  -- proj half: `proj a σ (label) = gFam … (label) = innerMsgToOuterTarget fin`, then unfold
  -- `section18CBoutAt … i0 (right e) = innerMsgToOuterTarget (section18InnerMsgAt … (right e) i0)`
  -- (rfl) and `hEq : fin = section18InnerMsgAt … (right e) i0`.
  rw [input.outerTree.proj_eq_leaf, leafProjReconstruct_proj,
    hproj CA dflt e i0 fin hmem hReads hEq, hEq]
  rfl

end

end
end PCP.MRTwoQuery
