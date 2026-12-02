import PCP.MRTwoQuery.Statements.Core
import PCP.MRTwoQuery.Section18.ProjCoreReduction
import PCP.MRTwoQuery.Section18.SatReconstruction

/-!
# The §18 composition geometry for Lemma 9.5 (RM-Hadamard case)

Lemma 9.5 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error", obtains the final
`RM ⋄ Had` LR algorithm as the §18 composition (Lemma 18.1) of the §9.3 outer RM-RR algorithm
with the §9.4 inner `RM ⋄ Had` algorithm. The geometric part of that composition (named "R2" in
the Lean declarations, as opposed to the numeric matching "R1") consists of a
`Section18Geometry` and, for every outer tuple family, the per-tuple data `Section18Section9`
(the read identity and the target outer assignments of Proposition 18.4). This file constructs
both from a `Lemma95R2RMHadCodeDomainRealization` (the RM-Hadamard code domains `F^m × L^τ` and
`F^w × L^τ` of the composition) and the point count
`|inner source points| = inner tuple count`.

The declarations after the structure `Lemma95R2Section18GeometryCore` live in its namespace.

## Main definitions

* `Lemma95R2Section18GeometryCore`, `ofConcreteRMHadCodewords`, `ConcreteR2Geom`: the §18
  geometry built from the RM-Hadamard codewords.
* `concreteR2HadamardGame`, `concreteR2RepeatedGame`: the Hadamard Tree-Path games at an outer
  left vertex, with positions in `L^τ`, respectively in the inner left vertices `A_in`.
* `concreteR2PathStrategyOfInnerDecodedFam`, `concreteR2TSat`, `concreteR2TCA`,
  `concreteR2TCAGamePerAout`: the path and tree provers of the satisfaction step in the proof of
  Proposition 18.4.
* `concreteR2SigmaDatum`, `concreteR2NaRep`, `concreteR2TargetUnexplainedRepUnion`: the
  σ-reconstruction datum, the §17 node-assignment family and the Tree-Path unexplained event.

## Main results

* `readBridge_ofConcreteRMHadCodewords`: the read identity of the proof of Lemma 18.1.
* `concreteR2TargetUnexplainedRepUnion_bound`: the unexplained event has probability at most `δ`
  (Proposition 18.4(b)).
* `concreteR2_section17_outerAssignments_withUnexplained`: the target outer assignments together
  with the unexplained event, as required by `Section18OuterTargetSatWithUnexplained`.
* `concreteR2Section9_of_rmHadCodewords`: `Section18Section9` holds for every outer tuple family.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

/--
The part of a `Section18Geometry` for Lemma 9.5 that `Lemma95R2RMHadCodeDomainRealization` does not
already determine. The realization supplies the subfield `L`, the point and value
decompositions, nonemptiness of the inner points and decoded messages, the decoded-message
transports `innerMsgToOuterTarget` and `messageTransport`, and the relative distance of the
inner code (see `toSection18Geometry`).

The remaining fields, each with the same meaning as the field of the same name in
`Section18Geometry`, are: the random queried points and their regularity, nonemptiness of the
inner left vertices, the honest inner left and right codewords with their consistency on outer
edges, the reading and satisfaction consistency of the completeness argument, and a uniform
bound on the inner soundness constant.
-/
structure Lemma95R2Section18GeometryCore
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) where
  randomPoint : Fin composition.inner.tupleCount → composition.inner.sourceDomain.Point
  innerANonempty : Nonempty composition.inner.uniformStructure.A
  innerLeftCodeword :
    (f : realization.composedDomain.Encoded) →
      (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
        composition.outer.sourceDomain.Point) →
      (composition.outer.instanceOf tuple).evalGraph.graph.A → composition.outerTree.Omega →
        composition.inner.sourceDomain.Encoded
  innerRightCodeword :
    (f : realization.composedDomain.Encoded) →
      (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
        composition.outer.sourceDomain.Point) →
      (composition.outer.instanceOf tuple).evalGraph.graph.B →
        composition.inner.sourceDomain.Encoded
  innerCodeword_consistency :
    ∀ (f : realization.composedDomain.Encoded)
      (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
        composition.outer.sourceDomain.Point)
      (e_out : (composition.outer.instanceOf tuple).evalGraph.graph.Edge),
      innerLeftCodeword f tuple ((composition.outer.instanceOf tuple).evalGraph.graph.left e_out)
          (composition.outerTree.readerOmega tuple
            ((composition.outer.instanceOf tuple).evalGraph.graph.label e_out))
        = innerRightCodeword f tuple ((composition.outer.instanceOf tuple).evalGraph.graph.right e_out)
  reading_consistency :
    ∀ (f : realization.composedDomain.Encoded)
      (tupleD' : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
        realization.composedDomain.Point)
      (e_out : (composition.outer.instanceOf
          (fun i j => (realization.composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.Edge)
      (q : Fin composition.outer.tupleArity),
      realization.composedValueEquiv
        ((FunctionDomain.encodedToDecoded composition.inner.sourceDomain
            (innerLeftCodeword f
              (fun i j => (realization.composedPointEquiv (tupleD' i j)).1)
              ((composition.outer.instanceOf
                (fun i j => (realization.composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.left
                  e_out)
              (composition.outerTree.readerOmega
                (fun i j => (realization.composedPointEquiv (tupleD' i j)).1)
                ((composition.outer.instanceOf
                  (fun i j => (realization.composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.label
                    e_out)))).1
          (realization.innerPointEquiv.symm
            (composition.outerTree.targetEvalPoints
              (fun i j => (realization.composedPointEquiv (tupleD' i j)).1)
              ((composition.outer.instanceOf
                (fun i j => (realization.composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.right
                  e_out) q,
              (realization.composedPointEquiv (tupleD'
                ((composition.outer.instanceOf
                  (fun i j => (realization.composedPointEquiv (tupleD' i j)).1)).evalGraph.tupleIndex
                    ((composition.outer.instanceOf
                      (fun i j => (realization.composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.right
                        e_out))
                q)).2)))
        = (f.1) (tupleD'
            ((composition.outer.instanceOf
              (fun i j => (realization.composedPointEquiv (tupleD' i j)).1)).evalGraph.tupleIndex
                ((composition.outer.instanceOf
                  (fun i j => (realization.composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.right
                    e_out))
            q)
  satisfaction_consistency :
    ∀ (f : realization.composedDomain.Encoded)
      (tupleD' : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
        realization.composedDomain.Point)
      (a_out : (composition.outer.instanceOf
          (fun i j => (realization.composedPointEquiv (tupleD' i j)).1)).evalGraph.graph.A)
      (a_in : composition.inner.uniformStructure.A),
      ∃ nodeVal : (composition.outerTree.treeShape
          (fun i j => (realization.composedPointEquiv (tupleD' i j)).1) a_out).Node →
          composition.inner.sourceDomain.Value,
        ∀ (ξ_out : composition.outerTree.Omega) (h : Fin composition.outer.params.depth),
          (FunctionDomain.encodedToDecoded composition.inner.sourceDomain
              (innerLeftCodeword f
                (fun i j => (realization.composedPointEquiv (tupleD' i j)).1) a_out ξ_out)).1
            (realization.innerPointEquiv.symm
              (composition.outerTree.pointSpec
                  (fun i j => (realization.composedPointEquiv (tupleD' i j)).1) a_out
                  (composition.outerTree.omegaToLeaf
                    (fun i j => (realization.composedPointEquiv (tupleD' i j)).1) a_out ξ_out) h,
                (realization.innerPointEquiv
                  (randomPoint (composition.inner.uniformStructure.tupleIndex a_in))).2))
          = nodeVal ((composition.outerTree.treeShape
              (fun i j => (realization.composedPointEquiv (tupleD' i j)).1) a_out).nodeAt
              (composition.outerTree.omegaToLeaf
                (fun i j => (realization.composedPointEquiv (tupleD' i j)).1) a_out ξ_out)
              ⟨h.1, by rw [composition.outerTree.treeShape_depth_eq]; exact Nat.lt_succ_of_lt h.2⟩)
  innerSoundnessConstant : ℝ
  innerSoundnessConstant_nonneg : 0 ≤ innerSoundnessConstant
  inner_soundnessConstant_le :
    ∀ tuple_in : Fin composition.inner.tupleCount → Fin composition.inner.tupleArity →
        composition.inner.sourceDomain.Point,
      (composition.inner.instanceOf tuple_in).soundnessConstant ≤ innerSoundnessConstant
  randomPointMultiplicity : ℕ
  randomPoint_regular :
    ∀ p : composition.inner.sourceDomain.Point,
      Fintype.card {i : Fin composition.inner.tupleCount // randomPoint i = p} =
        randomPointMultiplicity

namespace Lemma95R2Section18GeometryCore

/-- A bijection between inner tuple slots and inner source points, from the point count
`hcard : |inner source points| = inner tuple count` (Lemma 9.4). -/
noncomputable def innerRandomPointEquivOfCardEq
    {composition : Section18CompositionInput}
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) :
    Fin composition.inner.tupleCount ≃ composition.inner.sourceDomain.Point :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    exact hcard.symm)

/-- The queried-point family given by the bijection `innerRandomPointEquivOfCardEq`. -/
noncomputable def innerRandomPointOfCardEq
    {composition : Section18CompositionInput}
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) :
    Fin composition.inner.tupleCount → composition.inner.sourceDomain.Point :=
  innerRandomPointEquivOfCardEq hcard

/-- Every inner source point is the queried point of exactly one tuple slot of
`innerRandomPointOfCardEq`. -/
theorem innerRandomPoint_regular_of_card_eq
    {composition : Section18CompositionInput}
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (p : composition.inner.sourceDomain.Point) :
    Fintype.card {i : Fin composition.inner.tupleCount //
      innerRandomPointOfCardEq hcard i = p} = 1 := by
  change Fintype.card {i : Fin composition.inner.tupleCount //
      innerRandomPointEquivOfCardEq hcard i = p} = 1
  exact ConcreteInnerRMHad.randomPoint_regular_of_equiv
    (innerRandomPointEquivOfCardEq hcard) p

/-- The inner left vertex set is nonempty when the inner source points (which are nonempty)
are as many as the inner tuple slots: tuple slot `0` exists, and its fiber under the inner
`tupleIndex` has the positive size `tupleMultiplicity`. -/
theorem innerANonempty_of_card_eq_tupleCount
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) :
    Nonempty composition.inner.uniformStructure.A := by
  classical
  have hPointPos : 0 < Fintype.card composition.inner.sourceDomain.Point :=
    Fintype.card_pos_iff.mpr realization.inner_sourceDomain_point_nonempty
  have hTuplePos : 0 < composition.inner.tupleCount := by
    rw [← hcard]
    exact hPointPos
  let i : Fin composition.inner.tupleCount := ⟨0, hTuplePos⟩
  have hFiberCard :
      Fintype.card {a : composition.inner.uniformStructure.A //
          composition.inner.uniformStructure.tupleIndex a = i} =
        composition.inner.uniformStructure.tupleMultiplicity :=
    composition.inner.uniformStructure.tupleIndex_regular i
  have hFiberPos :
      0 < Fintype.card {a : composition.inner.uniformStructure.A //
          composition.inner.uniformStructure.tupleIndex a = i} := by
    rw [hFiberCard]
    exact composition.inner.uniformStructure.tupleMultiplicity_pos
  rcases Fintype.card_pos_iff.mp hFiberPos with ⟨a⟩
  exact ⟨a.1⟩

/--
For the §18 composition of the §9.3 and §9.4 outputs, the inner RM-Hadamard source has exactly
as many points as the inner construction has tuple slots.

This is the point count of Lemma 9.5: the source points are `F^w × L^τ`; the `L`-basis of `F`
gives `|F| = |L|^τ`, so there are `|F|^(w+1)` points, which is the tuple count by
`inner_tupleCount_eq`.
-/
theorem composition_inner_sourceDomain_point_card_eq_tupleCount_of_core
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {outerInput : Lemma93FinalRMRRConstructionInputRealized profile lemma93PolyQ}
    {outerOutput : Lemma93FinalRMRRConstructionOutput profile lemma93PolyQ outerInput.input}
    {innerInput : Lemma94InputProfiled profile}
    (innerRealization : Lemma94InputProfiledFaithfulRMHadRealization innerInput)
    {innerOutput : Lemma94OutputProfiled profile innerInput}
    (compositionCore : Lemma95R2CompositionCoreData outerOutput innerOutput)
    (outer_source_eq : outerInput.input.source = input.input.source.rm)
    (inner_source_rm_eq : innerInput.source.rm = outerOutput.algorithm.target)
    (inner_subfield_eq : innerInput.source.subfieldCard = input.input.source.subfieldCard)
    (inner_extensionDegree_eq :
      innerInput.source.extensionDegree = input.input.source.extensionDegree)
    (inner_tupleArity_eq :
      innerInput.tupleArity =
        outerOutput.algorithm.params.degLeft * outerOutput.algorithm.tupleArity +
          outerOutput.algorithm.params.depth + 1)
    (inner_tupleCount_eq :
      innerInput.tupleCount =
        outerOutput.algorithm.target.fieldCard ^ (outerOutput.algorithm.target.dimension + 1)) :
    let composition :=
      compositionCore.toComposition outer_source_eq inner_source_rm_eq inner_subfield_eq
        inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq
    Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount := by
  classical
  let realization := innerRealization
  let := realization.fieldF
  let := realization.fieldL
  let := realization.algebraLF
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  have hfieldVectorCard :
      Fintype.card realization.F =
        Fintype.card realization.L ^ innerInput.source.extensionDegree := by
    calc
      Fintype.card realization.F =
          Fintype.card (Fin innerInput.source.extensionDegree → realization.L) :=
            Fintype.card_congr realization.basis.equivFun.toEquiv
      _ = Fintype.card realization.L ^
            Fintype.card (Fin innerInput.source.extensionDegree) := by
          rw [Fintype.card_fun]
      _ = Fintype.card realization.L ^ innerInput.source.extensionDegree := by
          rw [Fintype.card_fin]
  have hpointRaw :
      Fintype.card innerInput.sourceDomain.Point =
        Fintype.card realization.F ^ innerInput.source.rm.dimension *
          Fintype.card realization.L ^ innerInput.source.extensionDegree := by
    rw [realization.sourceDomain_eq]
    change Fintype.card
        ((Fin innerInput.source.rm.dimension → realization.F) ×
          (Fin innerInput.source.extensionDegree → realization.L)) =
      Fintype.card realization.F ^ innerInput.source.rm.dimension *
        Fintype.card realization.L ^ innerInput.source.extensionDegree
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  have hpointFieldPow :
      Fintype.card innerInput.sourceDomain.Point =
        innerInput.source.rm.fieldCard ^ (innerInput.source.rm.dimension + 1) := by
    calc
      Fintype.card innerInput.sourceDomain.Point =
          Fintype.card realization.F ^ innerInput.source.rm.dimension *
            Fintype.card realization.L ^ innerInput.source.extensionDegree := hpointRaw
      _ = Fintype.card realization.F ^ innerInput.source.rm.dimension *
            Fintype.card realization.F := by
          rw [← hfieldVectorCard]
      _ = Fintype.card realization.F ^ (innerInput.source.rm.dimension + 1) := by
          rw [Nat.pow_succ]
      _ = innerInput.source.rm.fieldCard ^ (innerInput.source.rm.dimension + 1) := by
          rw [realization.fieldCard_eq]
  have htuple :
      innerInput.tupleCount =
        innerInput.source.rm.fieldCard ^ (innerInput.source.rm.dimension + 1) := by
    rw [inner_tupleCount_eq]
    rw [← inner_source_rm_eq]
  have hinnerSourceCard :
      Fintype.card innerInput.sourceDomain.Point = innerInput.tupleCount :=
    hpointFieldPow.trans htuple.symm
  let composition :=
    compositionCore.toComposition outer_source_eq inner_source_rm_eq inner_subfield_eq
      inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq
  change Fintype.card composition.inner.sourceDomain.Point =
    composition.inner.tupleCount
  change Fintype.card innerOutput.algorithm.sourceDomain.Point =
    innerOutput.algorithm.tupleCount
  rw [innerOutput.sourceDomain_eq, innerOutput.tupleCount_eq]
  exact hinnerSourceCard

/--
The §18 geometry core built from the RM-Hadamard codewords of `realization`.

The queried points are the bijection `innerRandomPointOfCardEq hcard`, so each point is hit once
(`randomPointMultiplicity = 1`). The honest codewords and the consistency fields are the
corresponding theorems about `realization` (`concreteInnerLeftCodewordOfReaderOmega`,
`concreteInnerRightCodewordOfComposed`, and their consistency, reading and satisfaction lemmas),
and the inner soundness constant is `composition.inner.soundnessConstant`.
-/
noncomputable def ofConcreteRMHadCodewords
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) :
    Lemma95R2Section18GeometryCore realization where
  randomPoint := innerRandomPointOfCardEq hcard
  innerANonempty := innerANonempty_of_card_eq_tupleCount realization hcard
  innerLeftCodeword :=
    fun f tuple a_out ξ_out =>
      realization.concreteInnerLeftCodewordOfReaderOmega f tuple a_out ξ_out
  innerRightCodeword :=
    fun f tuple b_out =>
      realization.concreteInnerRightCodewordOfComposed f tuple b_out
  innerCodeword_consistency := by
    intro f tuple e_out
    exact
      realization.concreteInnerCodeword_consistency_of_composedEncodingEdge_projectionFiberInvariant
        f tuple e_out
  reading_consistency := by
    intro f tupleD e_out q
    exact
      realization.concreteInnerLeftCodeword_reading_of_composedEncodingEdge_projectionFiberInvariant
        f tupleD e_out q
  satisfaction_consistency := by
    intro f tupleD a_out a_in
    exact
      realization.concreteInnerLeftCodeword_satisfaction_of_composedEncoding_chosenSection
        f
        (fun i j => (realization.composedPointEquiv (tupleD i j)).1)
        a_out
        ((realization.innerPointEquiv
          (innerRandomPointOfCardEq hcard
            (composition.inner.uniformStructure.tupleIndex a_in))).2)
  innerSoundnessConstant := composition.inner.soundnessConstant
  innerSoundnessConstant_nonneg := le_of_lt composition.inner.soundnessConstant_pos
  inner_soundnessConstant_le := by
    intro tuple_in
    exact composition.inner.output_soundnessConstant_le tuple_in
  randomPointMultiplicity := 1
  randomPoint_regular := innerRandomPoint_regular_of_card_eq hcard

/-- The `Section18Geometry` obtained from a geometry core, with the remaining fields (the
subfield, the point and value decompositions, the message transports, nonemptiness and the inner
code's relative distance) taken from `realization`. -/
noncomputable def toSection18Geometry
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    {realization : Lemma95R2RMHadCodeDomainRealization input composition}
    (core : Lemma95R2Section18GeometryCore realization) :
    Section18Geometry composition where
  L := realization.L
  fintypeL := realization.fintypeL
  decEqL := realization.decEqL
  innerPointEquiv := realization.innerPointEquiv
  composedDomain := realization.composedDomain
  composedPointEquiv := realization.composedPointEquiv
  composedValueEquiv := realization.composedValueEquiv
  randomPoint := core.randomPoint
  innerANonempty := core.innerANonempty
  innerPointNonempty := realization.inner_sourceDomain_point_nonempty
  innerLeftCodeword := core.innerLeftCodeword
  innerRightCodeword := core.innerRightCodeword
  innerCodeword_consistency := core.innerCodeword_consistency
  reading_consistency := core.reading_consistency
  satisfaction_consistency := core.satisfaction_consistency
  innerSoundnessConstant := core.innerSoundnessConstant
  innerSoundnessConstant_nonneg := core.innerSoundnessConstant_nonneg
  inner_soundnessConstant_le := core.inner_soundnessConstant_le
  innerMsgToOuterTarget := realization.concreteInnerMsgToOuterTarget
  messageTransport := realization.concreteMessageTransport
  innerSourceDecodedNonempty := realization.inner_sourceDomain_decoded_nonempty
  randomPointMultiplicity := core.randomPointMultiplicity
  randomPoint_regular := core.randomPoint_regular
  innerCodeRelativeDistance := realization.innerAgreementConstant
  innerCodeRelativeDistance_nonneg := realization.innerAgreementConstant_nonneg
  innerCodeRelativeDistance_le := realization.innerCodeRelativeDistance_le
  inner_code_relative_distance := realization.inner_sourceDomain_relativeDistance

/-- The §18 geometry of Lemma 9.5 built from the RM-Hadamard codewords of `realization` and
the point count `hcard`. -/
noncomputable def concreteSection18Geometry
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) :
    Section18Geometry composition :=
  (ofConcreteRMHadCodewords realization hcard).toSection18Geometry

/-- Abbreviation for `concreteSection18Geometry`. -/
noncomputable abbrev ConcreteR2Geom
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) :
    Section18Geometry composition :=
  concreteSection18Geometry realization hcard

/-- The inner point decomposition of `ConcreteR2Geom` is that of `realization`. -/
@[simp] theorem concreteR2Geom_innerPointEquiv
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) :
    (ConcreteR2Geom realization hcard).innerPointEquiv = realization.innerPointEquiv := rfl

/-- The composed point decomposition of `ConcreteR2Geom` is that of `realization`. -/
@[simp] theorem concreteR2Geom_composedPointEquiv
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) :
    (ConcreteR2Geom realization hcard).composedPointEquiv = realization.composedPointEquiv := rfl

/-- The value identification of `ConcreteR2Geom` is that of `realization`. -/
@[simp] theorem concreteR2Geom_composedValueEquiv
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) :
    (ConcreteR2Geom realization hcard).composedValueEquiv = realization.composedValueEquiv := rfl

/-- The type of outer tuple families of composed-domain points: for each outer tuple index and
slot, a point of `F^m × L^τ`. -/
abbrev ConcreteR2TupleD
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) : Type :=
  Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
    (ConcreteR2Geom realization hcard).composedDomain.Point

/-- The outer tuple of a composed tuple family: each composed point projected to its outer
source component (`Section18Geometry.outerTuple`). -/
abbrev ConcreteR2OuterTuple
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    {hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount}
    (tupleD : ConcreteR2TupleD realization hcard) :
    Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point :=
  (ConcreteR2Geom realization hcard).outerTuple composition tupleD

/-- The proposition that `Section18Section9` (the read identity and the target outer
assignments of Proposition 18.4) holds for `ConcreteR2Geom` and every outer tuple family. It is
proved by `concreteR2Section9_of_rmHadCodewords`. -/
abbrev ConcreteR2Section9Family
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) : Prop :=
  ∀ tupleD : ConcreteR2TupleD realization hcard,
    Section18Section9 composition (ConcreteR2Geom realization hcard) tupleD

/--
The §18 read identity `Section18ReadBridge` for `ConcreteR2Geom`.

This is the read identity in the proof of Lemma 18.1 (the edge `e_in` reads an element of the
transported list): if an inner fiber edge reads `fin` and the outer edge reads `fout` against the
target assignment `innerMsgToOuterTarget fin`, then the composed edge reads
`messageTransport fout` on every vertex slot. The proof extracts the inner vertex-slot read,
uses the outer read equality to identify the selected target polynomial with the selected source
polynomial, and transports the resulting Hadamard symbol across `composedValueEquiv`.
-/
theorem readBridge_ofConcreteRMHadCodewords
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) :
    let geom := ConcreteR2Geom realization hcard
    ∀ (tupleD : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
        geom.composedDomain.Point)
      (CA : (section18ComposedGraph composition geom tupleD).A →
        (section18ComposedSigmaA composition).Decoded)
      (CB : (section18ComposedGraph composition geom tupleD).B →
        composition.inner.uniformStructure.SigmaB.Decoded),
      Section18ReadBridge composition geom tupleD CA CB := by
  let geom : Section18Geometry composition :=
    ConcreteR2Geom realization hcard
  change ∀ (tupleD : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
        geom.composedDomain.Point)
      (CA : (section18ComposedGraph composition geom tupleD).A →
        (section18ComposedSigmaA composition).Decoded)
      (CB : (section18ComposedGraph composition geom tupleD).B →
        composition.inner.uniformStructure.SigmaB.Decoded),
      Section18ReadBridge composition geom tupleD CA CB
  intro tupleD CA CB e fin fout CAout hInner hOuter q
  classical
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let tupleOut := geom.outerTuple composition tupleD
  let Gout := (composition.outer.instanceOf tupleOut).evalGraph
  let e_idx := (geom.outEdges tupleOut (Gout.graph.left e.1)).symm ⟨e.1, rfl⟩
  let a_in := (section18InnerInstance composition geom tupleD e.1).left e.2
  let xy := tupleD (Gout.tupleIndex (Gout.graph.right e.1)) q
  let y := (realization.composedPointEquiv xy).2
  let pTarget :=
    FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
      (composition.outerTree.targetEvalPoints tupleOut (Gout.graph.right e.1) q)
  let xSource :=
    FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode
      (tupleOut (Gout.tupleIndex (Gout.graph.right e.1)) q)
  let innerPoint :=
    realization.innerPointEquiv.symm
      (composition.outerTree.targetEvalPoints tupleOut (Gout.graph.right e.1) q, y)
  have hInnerSlot :
      geom.composedValueEquiv
          ((section18InnerInstanceAt composition geom tupleD (Gout.graph.left e.1)
              (geom.readerOmega tupleOut (Gout.graph.label e.1))).eval a_in
            (section18RestrictSigmaA composition
              (CA ((section18ComposedGraph composition geom tupleD).left e))
              (geom.readerOmega tupleOut (Gout.graph.label e.1)))
            (section18VertexSlot composition e_idx q)) =
        geom.composedValueEquiv (fin.1 innerPoint) := by
    unfold GenericComposableEvaluationGraph.ReadsUnder at hInner
    have hslot := hInner (section18VertexSlot composition e_idx q)
    refine congrArg geom.composedValueEquiv ?_
    have hpoint :
        section18FiberTuple composition geom tupleD e.1
          ((composition.inner.output (section18FiberTuple composition geom tupleD e.1)).evalGraph.tupleIndex
            ((composition.inner.output (section18FiberTuple composition geom tupleD e.1)).evalGraph.graph.left
              e.2))
          (section18VertexSlot composition e_idx q) =
        innerPoint := by
      simp only [section18FiberTuple, section18QueriedPoints, section18VertexSlot, e_idx,
        Section18Geometry.targetEvalPoints, tupleOut, Gout, innerPoint, xy, y, geom,
        concreteR2Geom_innerPointEquiv, concreteR2Geom_composedPointEquiv,
        Equiv.apply_symm_apply]
      rfl
    rw [hpoint] at hslot
    simpa [section18InnerInstanceAt, section18InnerInstance, section18InnerGeneric,
      section18InducedInnerCA, section18ComposedGraph, section18FiberTuple,
      RightRegularRMHadLRConstructionAlgorithm.output, UniformLeftReaderLDRC.toLeftReader,
      UniformLeftReaderLDRC.constraintGraph, LeftReaderLDRC.toGeneric,
      LeftComposableEvaluationGraph.toGeneric, LeftComposableEvaluationGraph.EdgeReads,
      LeftComposableEvaluationGraph.VertexReads, a_in] using hslot
  have hOuterEval :
      MvPolynomial.eval pTarget (realization.innerSourceSelectedPolynomial fin) =
        MvPolynomial.eval xSource (realization.outerSourceSelectedPolynomial fout) := by
    let targetValue :=
      MvPolynomial.eval pTarget
        (realization.outerTargetSelectedPolynomial
          (realization.concreteInnerMsgToOuterTarget fin))
    let sourceValue :=
      MvPolynomial.eval xSource (realization.outerSourceSelectedPolynomial fout)
    have hReadValue :
        composition.outerTree.valueEquiv
            ((FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
              targetValue) =
          fout.1 (tupleOut (Gout.tupleIndex (Gout.graph.right e.1)) q) := by
      change
        composition.outerTree.valueEquiv
            ((FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                  (composition.outerTree.targetEvalPoints tupleOut (Gout.graph.right e.1) q))
                (realization.outerTargetSelectedPolynomial
                  (realization.concreteInnerMsgToOuterTarget fin)))) =
          fout.1 (tupleOut (Gout.tupleIndex (Gout.graph.right e.1)) q)
      exact
        realization.outerRightRead_selectedPolynomial_eval_at_targetEvalPoint
          tupleOut CAout (fun _ => realization.concreteInnerMsgToOuterTarget fin)
          e.1 fout hOuter q
    have hReadValueF :
        (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm
            targetValue =
          fout.1 (tupleOut (Gout.tupleIndex (Gout.graph.right e.1)) q) := by
      rw [← hReadValue]
      exact (realization.outerValueEquiv_code targetValue).symm
    have hSourceValue :
        (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm
            sourceValue =
          fout.1 (tupleOut (Gout.tupleIndex (Gout.graph.right e.1)) q) := by
      change
        (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm
            (MvPolynomial.eval
              (FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode
                (tupleOut (Gout.tupleIndex (Gout.graph.right e.1)) q))
              (realization.outerSourceSelectedPolynomial fout)) =
          fout.1 (tupleOut (Gout.tupleIndex (Gout.graph.right e.1)) q)
      exact
        realization.outerSourceSelectedPolynomial_eval_at_domainPoint fout
          (tupleOut (Gout.tupleIndex (Gout.graph.right e.1)) q)
    have hTargetSource : targetValue = sourceValue :=
      (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm.injective
        (hReadValueF.trans hSourceValue.symm)
    change
      MvPolynomial.eval pTarget (realization.innerSourceSelectedPolynomial fin) =
        sourceValue
    exact
      (realization.outerTargetSelectedPolynomial_innerMsgToOuterTarget_eval fin pTarget).symm.trans
        hTargetSource
  have hInnerPointCode :
      FunctionDomain.pointEquivOfEq realization.inner_sourceDomain_eq_code innerPoint =
        (pTarget, y) := by
    have hDecomp :
        realization.innerPointEquiv innerPoint =
          (composition.outerTree.targetEvalPoints tupleOut (Gout.graph.right e.1) q, y) := by
      simp [innerPoint]
    have hcode := realization.innerPointEquiv_code innerPoint
    rw [hDecomp] at hcode
    change (pTarget, y) =
      FunctionDomain.pointEquivOfEq realization.inner_sourceDomain_eq_code innerPoint at hcode
    exact hcode.symm
  have hFinTransport :
      geom.composedValueEquiv (fin.1 innerPoint) =
        (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval pTarget (realization.innerSourceSelectedPolynomial fin))) y) := by
    change
      realization.composedValueEquiv (fin.1 innerPoint) =
        (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval pTarget (realization.innerSourceSelectedPolynomial fin))) y)
    have hInnerValue :=
      realization.innerSourceSelectedPolynomial_symbol_at_domainPoint fin innerPoint
    change
      (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.inner_sourceDomain_eq_code innerPoint).1
                (realization.innerSourceSelectedPolynomial fin)))
            (FunctionDomain.pointEquivOfEq realization.inner_sourceDomain_eq_code innerPoint).2) =
        fin.1 innerPoint at hInnerValue
    rw [hInnerPointCode] at hInnerValue
    rw [← hInnerValue]
    exact
      realization.composedValueEquiv_code
        (RMHadEncoder.hadEncode (K := realization.L)
          (realization.vecOf
            (MvPolynomial.eval pTarget (realization.innerSourceSelectedPolynomial fin))) y)
  have hMessageTransport :
      (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval xSource (realization.outerSourceSelectedPolynomial fout))) y) =
        (realization.concreteMessageTransport fout).1 xy := by
    change
      (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode
                  (realization.composedPointEquiv xy).1)
                (realization.outerSourceSelectedPolynomial fout)))
            (realization.composedPointEquiv xy).2) =
        (realization.concreteMessageTransport fout).1 xy
    exact realization.concreteMessageTransport_selectedPolynomial_at_composedPoint fout xy
  change
    geom.composedValueEquiv
        ((section18InnerInstanceAt composition geom tupleD (Gout.graph.left e.1)
            (geom.readerOmega tupleOut (Gout.graph.label e.1))).eval a_in
          (section18RestrictSigmaA composition
            (CA ((section18ComposedGraph composition geom tupleD).left e))
            (geom.readerOmega tupleOut (Gout.graph.label e.1)))
          (section18VertexSlot composition e_idx q)) =
      (realization.concreteMessageTransport fout).1 xy
  have hEvalStep :
      (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval pTarget (realization.innerSourceSelectedPolynomial fin))) y) =
        (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval xSource (realization.outerSourceSelectedPolynomial fout))) y) := by
    rw [hOuterEval]
  exact hInnerSlot.trans (hFinTransport.trans (hEvalStep.trans hMessageTransport))

/--
The path answer of a decoded inner RM-Hadamard message at an outer target-domain point: a
Hadamard linear functional `L^τ → L`.

This is the instance, for Lemma 9.5, of `σ(h) = f_ξ(P(h))` in the proof of Proposition 18.4: a
decoded `RM ⋄ Had` inner message selects an RM polynomial, and evaluating that polynomial at
the outer path point gives a Hadamard linear functional in the Tree-Path range.
-/
noncomputable def concreteR2PathAnswerOfInnerDecoded
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : composition.inner.sourceDomain.Decoded)
    (p : composition.outer.targetDomain.Point) : by
      letI := realization.fieldF
      letI := realization.fieldL
      exact (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
        realization.L := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  exact
    ConcreteInnerRMHad.decodedPathFunctionalWithDegree
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.decodingDegree composition.outer.target.dimension
      realization.vecOf
      (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin)
      (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode p)

/--
Evaluation of `concreteR2PathAnswerOfInnerDecoded`: at `y`, the linear functional is the value of
the decoded `RM ⋄ Had` message (transported to the code domain by `inner_sourceDomain_eq_code`)
at the code point `(p, y)`.
-/
theorem concreteR2PathAnswerOfInnerDecoded_apply
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : composition.inner.sourceDomain.Decoded)
    (p : composition.outer.targetDomain.Point)
    (y : Fin composition.inner.source.extensionDegree → realization.L) : by
      let := realization.fieldF
      let := realization.fieldL
      exact
        concreteR2PathAnswerOfInnerDecoded realization fin p y =
          (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin).1
            (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode p, y) := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  unfold concreteR2PathAnswerOfInnerDecoded
  exact
    ConcreteInnerRMHad.decodedPathFunctionalWithDegree_apply
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.decodingDegree composition.outer.target.dimension
      realization.vecOf
      (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin)
      (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode p) y

/--
The Hadamard Tree-Path game `composition.hadamardGameAt tuple a_out` at the outer left vertex
`a_out`, with positions `L^τ` and range the `L`-linear functionals `L^τ → L` (a finite type via
evaluation).
-/
noncomputable def concreteR2HadamardGame
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A) :
    TreePathGame := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let : Fintype
      ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
        realization.L) := by
    classical
    exact Fintype.ofInjective
      (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
          realization.L =>
        fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
      (by
        intro f g hfg
        apply LinearMap.ext
        intro y
        exact congrFun hfg y)
  exact composition.hadamardGameAt tuple a_out realization.L
    (Fin composition.inner.source.extensionDegree → realization.L)

/-- The Hadamard Tree-Path game `concreteR2HadamardGame` at the left vertex of the outer edge
`e.1` of a composed edge `e`. -/
noncomputable abbrev concreteR2EdgeHadamardGame
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    {hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount}
    {tupleD : ConcreteR2TupleD realization hcard}
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD) :
    TreePathGame :=
  concreteR2HadamardGame realization (ConcreteR2OuterTuple realization tupleD)
    ((composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)

/--
**The inner-left Hadamard-coordinate map `y : A_in → V`** (paper Prop 18.4 item 3, the
repeated Hadamard code `E : 𝔽 → 𝕃^{|A_in|}`: position `a_in` reads the codeword at the
collapsed coordinate `y(a_in)`, the `𝕃^τ` block of the inner random queried point).  This is
the coordinate map of the repeated-position Tree-Path game (`repeatedHadamardTreePathGame`),
whose fiber-regularity is `section18_innerLeftPosition_regular`. -/
noncomputable def concreteR2InnerLeftCoord
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (a_in : composition.inner.uniformStructure.A) :
    Fin composition.inner.source.extensionDegree → realization.L :=
  ((ConcreteR2Geom realization hcard).innerPointEquiv
    ((ConcreteR2Geom realization hcard).randomPoint
      (composition.inner.uniformStructure.tupleIndex a_in))).2

/--
**The repeated-position Hadamard fiber constant `d`** (paper Prop 18.4 item 3): the constant
fiber size of the inner-left coordinate map, `|targetDomain.Point| · randomPointMultiplicity ·
tupleMultiplicity` (`section18_innerLeftPosition_regular`). -/
noncomputable def concreteR2InnerLeftCoordMult
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) : ℕ :=
  (Fintype.card composition.outer.targetDomain.Point *
      (ConcreteR2Geom realization hcard).randomPointMultiplicity) *
    composition.inner.uniformStructure.tupleMultiplicity

/-- Every fiber of the inner-left coordinate map has `concreteR2InnerLeftCoordMult` elements,
stated with `Nat.card` as `repeatedHadamardTreePathGame` requires; this is
`section18_innerLeftPosition_regular`. -/
theorem concreteR2InnerLeftCoord_regular
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (v : Fin composition.inner.source.extensionDegree → realization.L) :
    let := realization.fintypeL
    let := realization.decEqL
    Nat.card {p : composition.inner.uniformStructure.A //
        concreteR2InnerLeftCoord realization hcard p = v}
      = concreteR2InnerLeftCoordMult realization hcard := by
  classical
  let := realization.fintypeL
  let := realization.decEqL
  rw [Nat.card_eq_fintype_card]
  exact section18_innerLeftPosition_regular composition (ConcreteR2Geom realization hcard) v

/--
**The repeated-position Hadamard Tree-Path game of the satisfaction step** (Prop 18.4
items 1–3, the repeated Hadamard code `E : 𝔽 → 𝕃^{|A_in|}`).  The position type is
the inner left vertices `A_in = composition.inner.uniformStructure.A`; the coordinate map is
`concreteR2InnerLeftCoord` (the `a_in ↦ y(a_in)` collapse); the range is the Hadamard dual
`V →ₗ[L] L`; `encode g a_in := g (y a_in)`.  With positions indexed by `a_in`, a
per-`a_in` `C_A`-induced tree strategy `𝒯_CA` is a `TreeStrategy` of this game,
keyed by `a_in` rather than by the collapsed coordinate `y` (item 1, the tree prover). -/
noncomputable def concreteR2RepeatedGame
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (a_out : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) :
    TreePathGame := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let : Fintype
      ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
        realization.L) := by
    classical
    exact Fintype.ofInjective
      (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
          realization.L =>
        fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
      (by
        intro f g hfg
        apply LinearMap.ext
        intro y
        exact congrFun hfg y)
  let : Nonempty composition.inner.uniformStructure.A :=
    (ConcreteR2Geom realization hcard).innerANonempty
  exact repeatedHadamardTreePathGame
    (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out)
    realization.L
    (Fin composition.inner.source.extensionDegree → realization.L)
    composition.inner.uniformStructure.A
    (concreteR2InnerLeftCoord realization hcard)
    (concreteR2InnerLeftCoordMult realization hcard)
    (concreteR2InnerLeftCoord_regular realization hcard)

/--
**The tree prover of a node assignment** (Prop 18.4 item 1, the "Tree prover"). Given a
`Range`-valued node assignment `σ₁` on the outer satisfiability tree, the tree prover answers, at
the queried Hadamard position `x` and node `node`, with the encoding of `σ₁`'s value at that node:
`T x node = E(σ₁(node))(x)`, where on this game `encode g x = g x`.

`concreteR2TCA` applies it to the node assignment implied by the satisfaction of `C_A` (item 1's
`σ₁` from `sat_𝒢(a, C_A(a)) = true`); acceptance under path consistency is
`concreteR2TSat_accepts_of_pathConsistent`.
-/
noncomputable def concreteR2TSat
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (sigma1 : (concreteR2HadamardGame realization tuple a_out).Node →
      (concreteR2HadamardGame realization tuple a_out).Range) :
    (concreteR2HadamardGame realization tuple a_out).TreeStrategy :=
  fun x node => (concreteR2HadamardGame realization tuple a_out).encode (sigma1 node) x

/--
The path prover for a fixed outer left vertex and a decoded inner message `fin`.

At levels `h < depth` it answers with the Hadamard linear functional induced by `fin` at the outer
tree path point `P_{a,leaf}(h)`; the last level `h = depth` uses `defaultPoint`. The §18 path
queries only use the levels `h < depth`, whose answers are given by
`concreteR2PathStrategyOfInnerDecoded_prefix_apply`.
-/
noncomputable def concreteR2PathStrategyOfInnerDecoded
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (fin : composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point) : by
      letI := realization.fieldF
      letI := realization.fieldL
      letI := realization.fintypeL
      letI := realization.decEqL
      letI : Fintype
          ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
            realization.L) := by
        classical
        exact Fintype.ofInjective
          (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
              realization.L =>
            fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
          (by
            intro f g hfg
            apply LinearMap.ext
            intro y
            exact congrFun hfg y)
      exact
        (composition.hadamardGameAt tuple a_out realization.L
          (Fin composition.inner.source.extensionDegree → realization.L)).PathStrategy := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  intro leaf h
  by_cases hh : h.1 < composition.outer.params.depth
  · exact concreteR2PathAnswerOfInnerDecoded realization fin
      (composition.outerTree.pointSpec tuple a_out leaf ⟨h.1, hh⟩)
  · exact concreteR2PathAnswerOfInnerDecoded realization fin defaultPoint

/--
**The per-label path prover** (Prop 18.4, the map `σ_{a_out,j}`). At each leaf `ξ_out` it uses
the decoded inner message `msgOf ξ_out`, the paper's per-leaf assignment `σ_{a_out,j}(ξ_out)`;
otherwise it is defined like `concreteR2PathStrategyOfInnerDecoded`, which is the constant case
`msgOf = fun _ => fin`. The σ-reconstruction uses it to project the sampled leaf to the message
read on its edge. -/
noncomputable def concreteR2PathStrategyOfInnerDecodedFam
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (msgOf : (composition.outerTree.treeShape tuple a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point) : by
      letI := realization.fieldF
      letI := realization.fieldL
      letI := realization.fintypeL
      letI := realization.decEqL
      letI : Fintype
          ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
            realization.L) := by
        classical
        exact Fintype.ofInjective
          (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
              realization.L =>
            fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
          (by
            intro f g hfg
            apply LinearMap.ext
            intro y
            exact congrFun hfg y)
      exact
        (composition.hadamardGameAt tuple a_out realization.L
          (Fin composition.inner.source.extensionDegree → realization.L)).PathStrategy := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  intro leaf h
  by_cases hh : h.1 < composition.outer.params.depth
  · exact concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf)
      (composition.outerTree.pointSpec tuple a_out leaf ⟨h.1, hh⟩)
  · exact concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf) defaultPoint

/-- The single-message path prover is the constant special case of the per-label family. -/
theorem concreteR2PathStrategyOfInnerDecoded_eq_fam
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (fin : composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point) :
    concreteR2PathStrategyOfInnerDecoded realization tuple a_out fin defaultPoint =
      concreteR2PathStrategyOfInnerDecodedFam realization tuple a_out (fun _ => fin) defaultPoint := by
  rfl

/-- The path prover `concreteR2PathStrategyOfInnerDecoded`, as a path strategy of the game
`concreteR2HadamardGame … a_out`. -/
noncomputable def concreteR2PathStrategyGameOfInnerDecoded
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (fin : composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point) :
    (concreteR2HadamardGame realization tuple a_out).PathStrategy := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let : Fintype
      ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
        realization.L) := by
    classical
    exact Fintype.ofInjective
      (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
          realization.L =>
        fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
      (by
        intro f g hfg
        apply LinearMap.ext
        intro y
        exact congrFun hfg y)
  change
    (composition.hadamardGameAt tuple a_out realization.L
      (Fin composition.inner.source.extensionDegree → realization.L)).PathStrategy
  exact concreteR2PathStrategyOfInnerDecoded realization tuple a_out fin defaultPoint

/-- The per-label path prover `concreteR2PathStrategyOfInnerDecodedFam`, as a path strategy of the
game `concreteR2HadamardGame … a_out`. -/
noncomputable def concreteR2PathStrategyGameOfInnerDecodedFam
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (msgOf : (composition.outerTree.treeShape tuple a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point) :
    (concreteR2HadamardGame realization tuple a_out).PathStrategy := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let : Fintype
      ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
        realization.L) := by
    classical
    exact Fintype.ofInjective
      (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
          realization.L =>
        fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
      (by
        intro f g hfg
        apply LinearMap.ext
        intro y
        exact congrFun hfg y)
  change
    (composition.hadamardGameAt tuple a_out realization.L
      (Fin composition.inner.source.extensionDegree → realization.L)).PathStrategy
  exact concreteR2PathStrategyOfInnerDecodedFam realization tuple a_out msgOf defaultPoint

/-- **The tree prover accepts under path consistency** (the acceptance step in the proof of
Proposition 18.4, item 1). If the node assignment `nv` agrees with the path prover `P` along the
root-to-leaf path of `leaf` (`nv (nodeAt leaf h) = P leaf h` for every depth `h`), then the
Tree-Path verifier accepts `concreteR2TSat … nv` and `P` at position `x` and `leaf`: both provers
answer `encode (P leaf h) x` at every depth. -/
theorem concreteR2TSat_accepts_of_pathConsistent
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (nv : (concreteR2HadamardGame realization tuple a_out).Node →
      (concreteR2HadamardGame realization tuple a_out).Range)
    (P : (concreteR2HadamardGame realization tuple a_out).PathStrategy)
    (x : (concreteR2HadamardGame realization tuple a_out).Position)
    (leaf : (concreteR2HadamardGame realization tuple a_out).Leaf)
    (hpc : ∀ h : Fin ((concreteR2HadamardGame realization tuple a_out).depth + 1),
      nv ((concreteR2HadamardGame realization tuple a_out).nodeAt leaf h) = P leaf h) :
    (concreteR2HadamardGame realization tuple a_out).accepts
      (concreteR2TSat realization tuple a_out nv) P x leaf := by
  intro h
  show (concreteR2HadamardGame realization tuple a_out).encode
      (nv ((concreteR2HadamardGame realization tuple a_out).nodeAt leaf h)) x
    = (concreteR2HadamardGame realization tuple a_out).encode (P leaf h) x
  rw [hpc h]


/--
Evaluation of `concreteR2PathStrategyOfInnerDecoded` at the levels `h < depth`: the encoded path
answer at position `y` is the decoded inner message `fin` (transported to the code domain) at the
point `(pointSpec leaf h, y)`.
-/
theorem concreteR2PathStrategyOfInnerDecoded_prefix_apply
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (fin : composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point)
    (leaf : (composition.outerTree.treeShape tuple a_out).Leaf)
    (h : Fin composition.outer.params.depth)
    (y : Fin composition.inner.source.extensionDegree → realization.L) : by
      let := realization.fieldF
      let := realization.fieldL
      let := realization.fintypeL
      let := realization.decEqL
      let : Fintype
          ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
            realization.L) := by
        classical
        exact Fintype.ofInjective
          (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
              realization.L =>
            fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
          (by
            intro f g hfg
            apply LinearMap.ext
            intro y
            exact congrFun hfg y)
      exact
        (composition.hadamardGameAt tuple a_out realization.L
            (Fin composition.inner.source.extensionDegree → realization.L)).encode
          (concreteR2PathStrategyOfInnerDecoded realization tuple a_out fin defaultPoint leaf
            ⟨h.1, by
              change h.1 < (composition.outerTree.treeShape tuple a_out).depth + 1
              rw [composition.outerTree.treeShape_depth_eq tuple a_out]
              exact Nat.lt_succ_of_lt h.2⟩)
          y =
          (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin).1
            (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
              (composition.outerTree.pointSpec tuple a_out leaf h), y) := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  simp [Section18CompositionInput.hadamardGameAt, hadamardTreePathGame,
    concreteR2PathStrategyOfInnerDecoded,
    concreteR2PathAnswerOfInnerDecoded_apply]
  exact rfl

/--
Evaluation of the per-label path prover `concreteR2PathStrategyOfInnerDecodedFam` at the levels
`h < depth`: the encoded path answer at position `y` is the decoded message `msgOf leaf` committed
at that leaf (transported to the code domain) at the point `(pointSpec leaf h, y)`. This is the
per-leaf analogue of `concreteR2PathStrategyOfInnerDecoded_prefix_apply`. -/
theorem concreteR2PathStrategyOfInnerDecodedFam_prefix_apply
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (msgOf : (composition.outerTree.treeShape tuple a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point)
    (leaf : (composition.outerTree.treeShape tuple a_out).Leaf)
    (h : Fin composition.outer.params.depth)
    (y : Fin composition.inner.source.extensionDegree → realization.L) : by
      let := realization.fieldF
      let := realization.fieldL
      let := realization.fintypeL
      let := realization.decEqL
      let : Fintype
          ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
            realization.L) := by
        classical
        exact Fintype.ofInjective
          (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
              realization.L =>
            fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
          (by
            intro f g hfg
            apply LinearMap.ext
            intro y
            exact congrFun hfg y)
      exact
        (composition.hadamardGameAt tuple a_out realization.L
            (Fin composition.inner.source.extensionDegree → realization.L)).encode
          (concreteR2PathStrategyOfInnerDecodedFam realization tuple a_out msgOf defaultPoint leaf
            ⟨h.1, by
              change h.1 < (composition.outerTree.treeShape tuple a_out).depth + 1
              rw [composition.outerTree.treeShape_depth_eq tuple a_out]
              exact Nat.lt_succ_of_lt h.2⟩)
          y =
          (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code (msgOf leaf)).1
            (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
              (composition.outerTree.pointSpec tuple a_out leaf h), y) := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  simp [Section18CompositionInput.hadamardGameAt, hadamardTreePathGame,
    concreteR2PathStrategyOfInnerDecodedFam,
    concreteR2PathAnswerOfInnerDecoded_apply]
  exact rfl

/--
Readout from an explaining assignment list. Let `assignments` be a list of node assignments of
length at most `section18TargetOuterListLen composition δ` such that `leaf` is not unexplained by
it for the path prover `concreteR2PathStrategyGameOfInnerDecoded … fin defaultPoint`. Then for
each depth `h < depth` and position `y` there is an index `j0 < section18TargetOuterListLen
composition δ` (the paper's `j0 ∈ [l_in^*]`) whose assignment, encoded at `y` on the depth-`h`
ancestor of `leaf`, equals the decoded message `fin` at `(pointSpec leaf h, y)`.

The proof combines `TreePathGame.exists_bounded_index_value_of_not_unexplained` with
`concreteR2PathStrategyOfInnerDecoded_prefix_apply`.
-/
theorem concreteR2PathStrategyOfInnerDecoded_explainedIndex_apply
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (fin : composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point)
    (leaf : (composition.outerTree.treeShape tuple a_out).Leaf)
    (δ : ℝ)
    (assignments : List (concreteR2HadamardGame realization tuple a_out).NodeAssignment)
    (defaultAssignment : (concreteR2HadamardGame realization tuple a_out).NodeAssignment)
    (hLen : assignments.length ≤ section18TargetOuterListLen composition δ)
    (hExplained :
      ¬ (concreteR2HadamardGame realization tuple a_out).unexplainedBy
        (concreteR2PathStrategyGameOfInnerDecoded realization tuple a_out fin defaultPoint)
        assignments leaf)
    (h : Fin composition.outer.params.depth)
    (y : Fin composition.inner.source.extensionDegree → realization.L) : by
      let := realization.fieldF
      let := realization.fieldL
      let := realization.fintypeF
      let := realization.fintypeL
      let := realization.decEqF
      let := realization.decEqL
      let : Fintype
          ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
            realization.L) := by
        classical
        exact Fintype.ofInjective
          (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
              realization.L =>
            fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
          (by
            intro f g hfg
            apply LinearMap.ext
            intro y
            exact congrFun hfg y)
      let G := concreteR2HadamardGame realization tuple a_out
      let hfull : Fin (G.depth + 1) :=
        ⟨h.1, by
          change h.1 < (composition.outerTree.treeShape tuple a_out).depth + 1
          rw [composition.outerTree.treeShape_depth_eq tuple a_out]
          exact Nat.lt_succ_of_lt h.2⟩
      exact
        ∃ j0 ∈ List.range (section18TargetOuterListLen composition δ),
          G.encode
            (G.assignmentAtOrDefault assignments defaultAssignment j0 (G.nodeAt leaf hfull))
            y =
          (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin).1
            (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
              (composition.outerTree.pointSpec tuple a_out leaf h), y) := by
  classical
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let G := concreteR2HadamardGame realization tuple a_out
  let P := concreteR2PathStrategyGameOfInnerDecoded realization tuple a_out fin defaultPoint
  let hfull : Fin (G.depth + 1) :=
    ⟨h.1, by
      change h.1 < (composition.outerTree.treeShape tuple a_out).depth + 1
      rw [composition.outerTree.treeShape_depth_eq tuple a_out]
      exact Nat.lt_succ_of_lt h.2⟩
  obtain ⟨j0, hj0, hvalue⟩ :=
    G.exists_bounded_index_value_of_not_unexplained P assignments leaf defaultAssignment
      hLen hExplained
  refine ⟨j0, hj0, ?_⟩
  have hassign :
      G.assignmentAtOrDefault assignments defaultAssignment j0 (G.nodeAt leaf hfull) =
        P leaf hfull :=
    hvalue hfull
  have hencoded :
      G.encode
          (G.assignmentAtOrDefault assignments defaultAssignment j0 (G.nodeAt leaf hfull)) y =
        G.encode (P leaf hfull) y := by
    rw [hassign]
  refine hencoded.trans ?_
  simpa [G, P, hfull, concreteR2HadamardGame, concreteR2PathStrategyGameOfInnerDecoded]
    using
    concreteR2PathStrategyOfInnerDecoded_prefix_apply realization tuple a_out
      fin defaultPoint leaf h y

/--
Path readout on a sampled composed edge. Suppose the composed edge `e` is satisfied under
`(CA, CB)` and the sampled inner edge `e.2`, in the inner fiber over the outer edge `e.1`, reads
the decoded message `fin` under the induced inner assignments. Then there is a node table
`nodeVal` on the outer tree such that

* the inner evaluation of `CA` at every path slot `h'` equals `nodeVal` at the depth-`h'`
  ancestor of the sampled leaf, and
* at the given depth `h`, the path answer of `concreteR2PathStrategyOfInnerDecoded … fin`,
  encoded at the sampled Hadamard position `y`, equals `nodeVal` (transported to the code
  domain) at the depth-`h` ancestor.

The node table comes from `section18_satisfiesEdgeUnder_sampledPathNodeValue`.
-/
theorem concreteR2PathStrategyOfInnerDecoded_sampledNodeValue
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      (ConcreteR2Geom realization hcard).composedDomain.Point)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (CB : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).B →
      composition.inner.uniformStructure.SigmaB.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (fin : composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point)
    (hSat : (section18ComposedGraph composition
      (ConcreteR2Geom realization hcard) tupleD).SatisfiesEdgeUnder CA CB e)
    (hRead :
      (section18InnerGeneric composition
          (section18FiberTuple composition (ConcreteR2Geom realization hcard) tupleD e.1)).evalGraph.ReadsUnder
          (section18InducedInnerCA composition (ConcreteR2Geom realization hcard) tupleD e.1 CA)
          (section18InducedInnerCB composition (ConcreteR2Geom realization hcard) tupleD e.1 CB)
          e.2 fin)
    (h : Fin composition.outer.params.depth) : by
      let := realization.fieldF
      let := realization.fieldL
      let := realization.fintypeF
      let := realization.fintypeL
      let := realization.decEqF
      let := realization.decEqL
      let : Fintype
          ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
            realization.L) := by
        classical
        exact Fintype.ofInjective
          (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
              realization.L =>
            fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
          (by
            intro f g hfg
            apply LinearMap.ext
            intro y
            exact congrFun hfg y)
      exact
        let geom := ConcreteR2Geom realization hcard
        let tupleOut := geom.outerTuple composition tupleD
        let Gout := (composition.outer.instanceOf tupleOut).evalGraph
        let leaf := section18TreePathLeafAt composition geom tupleD e.1
        let y := section18TreePathPositionAt composition geom tupleD e
        ∃ nodeVal :
            (composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).Node →
              composition.inner.sourceDomain.Value,
          (∀ h' : Fin composition.outer.params.depth,
            (section18InnerInstance composition geom tupleD e.1).eval
                ((section18InnerInstance composition geom tupleD e.1).left e.2)
                (section18RestrictSigmaA composition
                  (CA ((section18ComposedGraph composition geom tupleD).left e))
                  (geom.readerOmega tupleOut (Gout.graph.label e.1)))
                (section18PathSlot composition h') =
              nodeVal
                ((composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).nodeAt
                  leaf
                  ⟨h'.1, by
                    rw [composition.outerTree.treeShape_depth_eq]
                    exact Nat.lt_succ_of_lt h'.2⟩)) ∧
            (composition.hadamardGameAt tupleOut (Gout.graph.left e.1) realization.L
                (Fin composition.inner.source.extensionDegree → realization.L)).encode
              (concreteR2PathStrategyOfInnerDecoded realization tupleOut (Gout.graph.left e.1)
                fin defaultPoint leaf
                ⟨h.1, by
                  change h.1 <
                    (composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).depth + 1
                  rw [composition.outerTree.treeShape_depth_eq tupleOut (Gout.graph.left e.1)]
                  exact Nat.lt_succ_of_lt h.2⟩)
              y =
            FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
              (nodeVal
                ((composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).nodeAt
                  leaf
                  ⟨h.1, by
                    rw [composition.outerTree.treeShape_depth_eq]
                    exact Nat.lt_succ_of_lt h.2⟩)) := by
  classical
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let : Fintype
      ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
        realization.L) := by
    classical
    exact Fintype.ofInjective
      (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
          realization.L =>
        fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
      (by
        intro f g hfg
        apply LinearMap.ext
        intro y
        exact congrFun hfg y)
  let geom : Section18Geometry composition :=
    ConcreteR2Geom realization hcard
  let tupleOut := geom.outerTuple composition tupleD
  let Gout := (composition.outer.instanceOf tupleOut).evalGraph
  let leaf := section18TreePathLeafAt composition geom tupleD e.1
  let y := section18TreePathPositionAt composition geom tupleD e
  let hfull : Fin ((composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).depth + 1) :=
    ⟨h.1, by
      rw [composition.outerTree.treeShape_depth_eq tupleOut (Gout.graph.left e.1)]
      exact Nat.lt_succ_of_lt h.2⟩
  obtain ⟨nodeVal, hnode⟩ :=
    section18_satisfiesEdgeUnder_sampledPathNodeValue composition geom tupleD CA CB e hSat
  refine ⟨nodeVal, ?_, ?_⟩
  · intro h'
    simpa [geom, tupleOut, Gout, leaf] using hnode h'
  · let innerPoint : composition.inner.sourceDomain.Point :=
      realization.innerPointEquiv.symm
        (composition.outerTree.pointSpec tupleOut (Gout.graph.left e.1) leaf h, y)
    let codePoint :
        (ConcreteInnerRMHad.codeInnerDomWithDegree
          (F := realization.F) (L := realization.L)
          composition.inner.source.rm.decodingDegree composition.outer.target.dimension
          realization.vecOf).Point :=
      (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
        (composition.outerTree.pointSpec tupleOut (Gout.graph.left e.1) leaf h), y)
    have hReadPath :
        (section18InnerInstance composition geom tupleD e.1).eval
            ((section18InnerInstance composition geom tupleD e.1).left e.2)
            (section18RestrictSigmaA composition
              (CA ((section18ComposedGraph composition geom tupleD).left e))
              (geom.readerOmega tupleOut (Gout.graph.label e.1)))
            (section18PathSlot composition h) =
          fin.1 innerPoint := by
      have hRead' :
          ∀ j : Fin composition.inner.tupleArity,
            (composition.inner.instanceOf
                (section18FiberTuple composition geom tupleD e.1)).eval
                ((section18InnerInstance composition geom tupleD e.1).left e.2)
                (section18InducedInnerCA composition geom tupleD e.1 CA
                  ((section18InnerInstance composition geom tupleD e.1).left e.2)) j =
              fin.1 (section18FiberTuple composition geom tupleD e.1
                (composition.inner.uniformStructure.tupleIndex
                  ((section18InnerInstance composition geom tupleD e.1).left e.2)) j) :=
        hRead
      have hslot := hRead' (section18PathSlot composition h)
      have hfiber :
          section18FiberTuple composition geom tupleD e.1
              (composition.inner.uniformStructure.tupleIndex
                ((section18InnerInstance composition geom tupleD e.1).left e.2))
              (section18PathSlot composition h) =
            innerPoint := by
        exact section18FiberTuple_pathSlot_eq_treePathSample composition geom tupleD e h
      rw [hfiber] at hslot
      simpa [section18InnerInstance, section18InnerInstanceAt, section18InnerGeneric,
        section18InducedInnerCA, section18InducedInnerCB, section18ComposedGraph,
        section18FiberTuple, section18QueriedPoints,
        RightRegularRMHadLRConstructionAlgorithm.output, UniformLeftReaderLDRC.toLeftReader,
        UniformLeftReaderLDRC.constraintGraph, LeftReaderLDRC.toGeneric,
        LeftComposableEvaluationGraph.toGeneric, LeftComposableEvaluationGraph.EdgeReads,
        LeftComposableEvaluationGraph.VertexReads,
        geom, tupleOut, Gout,
        leaf, innerPoint] using hslot
    have hNodeAt :
        (section18InnerInstance composition geom tupleD e.1).eval
            ((section18InnerInstance composition geom tupleD e.1).left e.2)
            (section18RestrictSigmaA composition
              (CA ((section18ComposedGraph composition geom tupleD).left e))
              (geom.readerOmega tupleOut (Gout.graph.label e.1)))
            (section18PathSlot composition h) =
          nodeVal
            ((composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).nodeAt
              leaf hfull) := by
      simpa [geom, tupleOut, Gout, leaf, hfull] using hnode h
    have hFinNode :
        fin.1 innerPoint =
          nodeVal
            ((composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).nodeAt
              leaf hfull) :=
      hReadPath.symm.trans hNodeAt
    have hCodePoint :
        FunctionDomain.pointEquivOfEq realization.inner_sourceDomain_eq_code innerPoint =
          codePoint := by
      have hDecomp :
          realization.innerPointEquiv innerPoint =
            (composition.outerTree.pointSpec tupleOut (Gout.graph.left e.1) leaf h, y) := by
        exact Equiv.apply_symm_apply realization.innerPointEquiv
          (composition.outerTree.pointSpec tupleOut (Gout.graph.left e.1) leaf h, y)
      have hcode := realization.innerPointEquiv_code innerPoint
      rw [hDecomp] at hcode
      change codePoint =
        FunctionDomain.pointEquivOfEq realization.inner_sourceDomain_eq_code innerPoint at hcode
      exact hcode.symm
    have hDecodedValue :
        (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin).1
            codePoint =
          FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
            (fin.1 innerPoint) := by
      exact
        (FunctionDomain.decodedEquivOfEq_apply realization.inner_sourceDomain_eq_code fin
              codePoint).trans
          (congrArg (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code)
            (congrArg fin.1 ((Equiv.symm_apply_eq _).mpr hCodePoint.symm)))
    have hPrefix :=
      concreteR2PathStrategyOfInnerDecoded_prefix_apply realization tupleOut
        (Gout.graph.left e.1) fin defaultPoint leaf h y
    have hEnc :
        (composition.hadamardGameAt tupleOut (Gout.graph.left e.1) realization.L
              (Fin composition.inner.source.extensionDegree → realization.L)).encode
            (concreteR2PathStrategyOfInnerDecoded realization tupleOut (Gout.graph.left e.1)
              fin defaultPoint leaf hfull)
            y =
          (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin).1
            codePoint := by
      simpa [codePoint, hfull, geom, tupleOut, Gout, leaf, y,
        Section18CompositionInput.hadamardGameAt, hadamardTreePathGame,
        Lemma95R2RMHadCodeDomainRealization.innerCodeDomain,
        ConcreteInnerRMHad.codeInnerDomWithDegree2] using hPrefix
    have hNodeStep :
        FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
            (fin.1 innerPoint) =
          FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
            (nodeVal
              ((composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).nodeAt
                leaf hfull)) :=
      congrArg (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code) hFinNode
    exact hEnc.trans (hDecodedValue.trans hNodeStep)

/--
Readout from an explaining assignment list on a sampled composed edge. Under the hypotheses of
`concreteR2PathStrategyOfInnerDecoded_sampledNodeValue`, and if the sampled outer leaf is not
unexplained by the list `assignments` (of length at most `section18TargetOuterListLen composition
δ`) for the path prover of `fin`, there is a node table `nodeVal` as in that theorem and an index
`j0 < section18TargetOuterListLen composition δ` whose assignment, encoded at the sampled
position `y` on the depth-`h` ancestor of the sampled leaf, equals `nodeVal` (transported to the
code domain) at that node. It combines `concreteR2PathStrategyOfInnerDecoded_sampledNodeValue`
with `concreteR2PathStrategyOfInnerDecoded_explainedIndex_apply`.
-/
theorem concreteR2ExplainedAssignment_sampledNodeValue
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (CB : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).B →
      composition.inner.uniformStructure.SigmaB.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (fin : composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point)
    (δ : ℝ)
    (assignments : List (concreteR2EdgeHadamardGame realization e).NodeAssignment)
    (defaultAssignment : (concreteR2EdgeHadamardGame realization e).NodeAssignment)
    (hLen : assignments.length ≤ section18TargetOuterListLen composition δ)
    (hExplained :
      ¬ (concreteR2EdgeHadamardGame realization e).unexplainedBy
        (concreteR2PathStrategyGameOfInnerDecoded realization
          (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          fin defaultPoint)
        assignments (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard)
          tupleD e.1))
    (hSat : (section18ComposedGraph composition
      (ConcreteR2Geom realization hcard) tupleD).SatisfiesEdgeUnder CA CB e)
    (hRead :
      (section18InnerGeneric composition
          (section18FiberTuple composition (ConcreteR2Geom realization hcard) tupleD e.1)).evalGraph.ReadsUnder
          (section18InducedInnerCA composition (ConcreteR2Geom realization hcard) tupleD e.1 CA)
          (section18InducedInnerCB composition (ConcreteR2Geom realization hcard) tupleD e.1 CB)
          e.2 fin)
    (h : Fin composition.outer.params.depth) : by
      let := realization.fieldF
      let := realization.fieldL
      let := realization.fintypeF
      let := realization.fintypeL
      let := realization.decEqF
      let := realization.decEqL
      let : Fintype
          ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
            realization.L) := by
        classical
        exact Fintype.ofInjective
          (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
              realization.L =>
            fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
          (by
            intro f g hfg
            apply LinearMap.ext
            intro y
            exact congrFun hfg y)
      exact
        let geom := ConcreteR2Geom realization hcard
        let tupleOut := ConcreteR2OuterTuple realization tupleD
        let Gout := (composition.outer.instanceOf tupleOut).evalGraph
        let G := concreteR2EdgeHadamardGame realization e
        let leaf := section18TreePathLeafAt composition geom tupleD e.1
        let y := section18TreePathPositionAt composition geom tupleD e
        let hfull : Fin (G.depth + 1) :=
          ⟨h.1, by
            change h.1 <
              (composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).depth + 1
            rw [composition.outerTree.treeShape_depth_eq tupleOut (Gout.graph.left e.1)]
            exact Nat.lt_succ_of_lt h.2⟩
        ∃ nodeVal :
            (composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).Node →
              composition.inner.sourceDomain.Value,
          (∀ h' : Fin composition.outer.params.depth,
            (section18InnerInstance composition geom tupleD e.1).eval
                ((section18InnerInstance composition geom tupleD e.1).left e.2)
                (section18RestrictSigmaA composition
                  (CA ((section18ComposedGraph composition geom tupleD).left e))
                  (geom.readerOmega tupleOut (Gout.graph.label e.1)))
                (section18PathSlot composition h') =
              nodeVal
                ((composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).nodeAt
                  leaf
                  ⟨h'.1, by
                    rw [composition.outerTree.treeShape_depth_eq]
                    exact Nat.lt_succ_of_lt h'.2⟩)) ∧
            ∃ j0 ∈ List.range (section18TargetOuterListLen composition δ),
              G.encode
                (G.assignmentAtOrDefault assignments defaultAssignment j0 (G.nodeAt leaf hfull))
                y =
              FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
                (nodeVal
                  ((composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).nodeAt
                    leaf hfull)) := by
  classical
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let : Fintype
      ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
        realization.L) := by
    classical
    exact Fintype.ofInjective
      (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
          realization.L =>
        fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
      (by
        intro f g hfg
        apply LinearMap.ext
        intro y
        exact congrFun hfg y)
  let geom := ConcreteR2Geom realization hcard
  let tupleOut := ConcreteR2OuterTuple realization tupleD
  let Gout := (composition.outer.instanceOf tupleOut).evalGraph
  let G := concreteR2EdgeHadamardGame realization e
  let leaf := section18TreePathLeafAt composition geom tupleD e.1
  let y := section18TreePathPositionAt composition geom tupleD e
  let hfull : Fin (G.depth + 1) :=
    ⟨h.1, by
      change h.1 < (composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).depth + 1
      rw [composition.outerTree.treeShape_depth_eq tupleOut (Gout.graph.left e.1)]
      exact Nat.lt_succ_of_lt h.2⟩
  obtain ⟨nodeVal, hnode, hpath⟩ :=
    concreteR2PathStrategyOfInnerDecoded_sampledNodeValue realization hcard tupleD CA CB e
      fin defaultPoint hSat hRead h
  refine ⟨nodeVal, hnode, ?_⟩
  obtain ⟨j0, hj0, hindexed⟩ :=
    concreteR2PathStrategyOfInnerDecoded_explainedIndex_apply realization tupleOut
      (Gout.graph.left e.1) fin defaultPoint leaf δ assignments defaultAssignment hLen
      hExplained h y
  refine ⟨j0, hj0, ?_⟩
  have hdecodedPath :
      (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin).1
          (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
            (composition.outerTree.pointSpec tupleOut (Gout.graph.left e.1) leaf h), y) =
        (composition.hadamardGameAt tupleOut (Gout.graph.left e.1) realization.L
            (Fin composition.inner.source.extensionDegree → realization.L)).encode
          (concreteR2PathStrategyOfInnerDecoded realization tupleOut (Gout.graph.left e.1)
            fin defaultPoint leaf hfull)
          y := by
    symm
    simpa [G, hfull, concreteR2EdgeHadamardGame, concreteR2HadamardGame,
      concreteR2PathStrategyGameOfInnerDecoded, Section18CompositionInput.hadamardGameAt,
      hadamardTreePathGame, Lemma95R2RMHadCodeDomainRealization.innerCodeDomain,
      ConcreteInnerRMHad.codeInnerDomWithDegree2] using
      concreteR2PathStrategyOfInnerDecoded_prefix_apply realization tupleOut
        (Gout.graph.left e.1) fin defaultPoint leaf h y
  have hpathValue :
      (composition.hadamardGameAt tupleOut (Gout.graph.left e.1) realization.L
          (Fin composition.inner.source.extensionDegree → realization.L)).encode
        (concreteR2PathStrategyOfInnerDecoded realization tupleOut (Gout.graph.left e.1)
          fin defaultPoint leaf hfull)
        y =
      FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
        (nodeVal
          ((composition.outerTree.treeShape tupleOut (Gout.graph.left e.1)).nodeAt
            leaf hfull)) := by
    exact hpath
  exact hindexed.trans (hdecodedPath.trans hpathValue)

/-! ## The σ-reconstruction datum

`sigma_outerTargetSatWithUnexplained` reduces `Section18OuterTargetSatWithUnexplained` to four
inputs: a `SigmaReconstructionDatum`, the node-assignment family `na`, a Tree-Path event
`targetUnexplained` of small probability, and the per-edge two-index projection guarantee. This
section constructs the datum for `ConcreteR2Geom` (Definition 7.5(1) and the reconstruction in
the proof of Proposition 18.4), using `sigmaReconstructionDatum_ofPerAout_viaLaw`. -/

/-- The `Fintype` instance on the Hadamard symbols `(Fin τ → L) →ₗ[L] L`, obtained by injecting
the linear functionals into the function space `(Fin τ → L) → L`. -/
@[reducible] noncomputable def concreteR2LinFintype
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    let := realization.fieldL
    Fintype ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
      realization.L) := by
  classical
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  exact Fintype.ofInjective
    (fun f : (Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
        realization.L =>
      fun y : Fin composition.inner.source.extensionDegree → realization.L => f y)
    (by
      intro f g hfg
      apply LinearMap.ext
      intro y
      exact congrFun hfg y)

/-- Per-vertex reconstruction data for Definition 7.5(1) (the reconstruction in the proof of
Proposition 18.4). There is a family, indexed by the outer left vertices `a_out`, of
`ReconstructSatDatum`s with values in the Hadamard symbols `(Fin τ → L) →ₗ[L] L`, such that each
has the outer reader's tree shape `treeShape … a_out`, and for every outer assignment `σ` its
leaf-evaluation table is tree-consistent iff the outer reader's `leafEvalOf … a_out σ` is. These
are the inputs of `sigmaReconstructionDatum_ofPerAout_viaLaw`.

The datum at `a_out` has `Sat` equal to the outer graph's `sat a_out`, leaf table
`φ ∘ outerTree.leafEvalOf σ` and reconstruction `(outerTree_reconstruct … (φ.symm ∘ na)).choose`,
where `φ : outer.targetDomain.Value ≃ ((Fin τ → L) →ₗ[L] L)` is the §15 Hadamard value duality
`c ↦ (y ↦ ∑ i, vecOf c i * y i)`: the identification of the value type with `F`
(`outerTargetDomain_eq_rmCode`), then the bijection `vecOf : F → (Fin τ → L)`, then the
self-duality `(Pi.basisFun L).constr`. Its `sat_iff` and the alignment of the leaf tables follow
from `outerTree.sat_treeSat_iff` and `treeConsistent_equiv_congr`. -/
theorem concreteR2PerAoutSatDatum
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard) :
    let := realization.fieldL
    let := realization.fintypeL
    let := realization.decEqL
    let := concreteR2LinFintype realization
    ∃ perAout : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        ReconstructSatDatum
          ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
            realization.L)
          (composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).SigmaA.Decoded,
      (∀ a_out, (perAout a_out).S =
        composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out) ∧
      (∀ a_out (σ : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).SigmaA.Decoded),
        TreeConsistent (perAout a_out).S ((perAout a_out).leafEvalOf σ) ↔
          TreeConsistent
            (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out)
            (composition.outerTree.leafEvalOf (ConcreteR2OuterTuple realization tupleD)
              a_out σ)) := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  let := realization.fieldF
  let := realization.fintypeF
  let := realization.decEqF
  classical
  -- The §15 Hadamard value duality `φ(c)(y) = ∑ i, vecOf c i * y i`.
  let vecEquiv : realization.F ≃
      (Fin composition.inner.source.extensionDegree → realization.L) :=
    Equiv.ofBijective realization.vecOf
      ⟨realization.vecOf_injective, realization.vecOf_surjective⟩
  let dualEquiv :
      (Fin composition.inner.source.extensionDegree → realization.L) ≃ₗ[realization.L]
        ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
          realization.L) :=
    (Pi.basisFun realization.L (Fin composition.inner.source.extensionDegree)).constr realization.L
  let φ : composition.outer.targetDomain.Value ≃
      ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
        realization.L) :=
    (FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).trans
      (vecEquiv.trans dualEquiv.toEquiv)
  refine ⟨fun a_out =>
    { S := composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out
      Sat := (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.sat a_out
      leafEvalOf := fun σ ξ h =>
        φ (composition.outerTree.leafEvalOf (ConcreteR2OuterTuple realization tupleD)
          a_out σ ξ h)
      sat_iff := fun σ => by
        rw [composition.outerTree.sat_treeSat_iff (ConcreteR2OuterTuple realization tupleD)
          a_out σ]
        exact (treeConsistent_equiv_congr _ φ _).symm
      reconstruct' := fun na =>
        (composition.outerTree_reconstruct (ConcreteR2OuterTuple realization tupleD) a_out
          (fun node => φ.symm (na node))).choose
      reconstruct_consistent' := fun na ξ h => by
        have hspec := (composition.outerTree_reconstruct
          (ConcreteR2OuterTuple realization tupleD) a_out
          (fun node => φ.symm (na node))).choose_spec ξ h
        simp only [hspec, Equiv.apply_symm_apply] }, ?_, ?_⟩
  · intro a_out; rfl
  · intro a_out σ
    exact treeConsistent_equiv_congr _ φ
      (composition.outerTree.leafEvalOf (ConcreteR2OuterTuple realization tupleD) a_out σ)

/-- The `SigmaReconstructionDatum` for `ConcreteR2Geom`, assembled from the per-vertex family
`concreteR2PerAoutSatDatum` by `sigmaReconstructionDatum_ofPerAout_viaLaw`. -/
noncomputable def concreteR2SigmaDatum
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard) :
    let := realization.fieldL
    let := realization.fintypeL
    let := realization.decEqL
    let := concreteR2LinFintype realization
    SigmaReconstructionDatum composition (ConcreteR2Geom realization hcard) tupleD
      realization.L (Fin composition.inner.source.extensionDegree → realization.L) := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  exact sigmaReconstructionDatum_ofPerAout_viaLaw
    (K := realization.L) (V := Fin composition.inner.source.extensionDegree → realization.L)
    (concreteR2PerAoutSatDatum realization hcard tupleD).choose
    (concreteR2PerAoutSatDatum realization hcard tupleD).choose_spec.1
    (concreteR2PerAoutSatDatum realization hcard tupleD).choose_spec.2

/-! ## The Tree-Path games of the satisfaction step: thresholds, provers and list extraction -/

/-- A default point of the outer target domain: the target component of `innerPointEquiv` applied
to some inner source point (one exists by `inner_sourceDomain_point_nonempty`). The type
`outer.targetDomain.Point` has no `Nonempty` instance of its own. -/
noncomputable def concreteR2DefaultOuterPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    composition.outer.targetDomain.Point :=
  (realization.innerPointEquiv
    (Classical.choice realization.inner_sourceDomain_point_nonempty)).1

/-- Admissibility of the Hadamard Tree-Path threshold (proof of Proposition 18.4): for
`δ_min ≤ δ < 1`, where `δ_min` is the `deltaMin` of the composed quality, the Tree-Path value
`2·(1/|L|)^(1/2^depth_out)` (with `depth_out = outer.params.depth`) is at most the §17 inner
threshold `section18InnerThreshold' composition δ = δ/(l'_in(δ)+1)`.

The `Section18CompositionInput` fields `inner_deltaMin_small` and `inner_code_small` do not imply
this bound: they control `inner.quality.deltaMin` and the inner-code distance `d'/|F| + 1/|L|`,
and the Hadamard Tree-Path value is not one of the terms of the maximum
`lemma181CompositionDeltaMin`. The bound is the field
`Lemma95R2RMHadCodeDomainRealization.hadamard_treePath_deltaMin_small` (the paper's choice of
`|L|` large relative to `depth_out` and `l'_in(δ)`), stated at `δ = δ_min`; the proof extends it
to `δ_min ≤ δ` by monotonicity of the threshold (`section18InnerThreshold'_mono`). -/
theorem concreteR2_hadamardTreePath_deltaMin_le_innerThreshold
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1) :
    let := realization.fieldL
    let := realization.fintypeL
    let := realization.decEqL
    2 * Real.rpow (1 / (Fintype.card realization.L : ℝ))
          (1 / ((2 ^ composition.outer.params.depth : ℕ) : ℝ))
      ≤ section18InnerThreshold' composition δ := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  -- The field gives the bound at `δ_min`; monotonicity lifts it to `δ_min ≤ δ`.
  refine le_trans realization.hadamard_treePath_deltaMin_small ?_
  exact section18InnerThreshold'_mono composition
    (section18ComposedQuality composition).deltaMin_pos hδ hδ1

/-- Inner-threshold admissibility of the Hadamard Tree-Path game at each outer left vertex `a_out`
(the hypothesis of Prop 18.4(b) required by `section18_satisfactionStep_targetIndexedReadout`):
for `δ_min ≤ δ < 1`, the `deltaMin` of `concreteR2HadamardGame … a_out` is at most
`section18InnerThreshold' composition δ`. That `deltaMin` is `2·(1/|L|)^(1/2^depth)`
(`hadamardTreePathGame_deltaMin`) and the tree depth is `outer.params.depth`
(`treeShape_depth_eq`), so this is `concreteR2_hadamardTreePath_deltaMin_le_innerThreshold`. -/
theorem concreteR2HadamardGame_deltaMin_le
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (a_out : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) :
    (concreteR2HadamardGame realization (ConcreteR2OuterTuple realization tupleD) a_out).deltaMin
      ≤ section18InnerThreshold' composition δ := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  -- The `deltaMin` of the Hadamard Tree-Path game is `2·(1/|L|)^(1/2^depth)`.
  rw [show (concreteR2HadamardGame realization (ConcreteR2OuterTuple realization tupleD)
        a_out).deltaMin
      = (hadamardTreePathGame
          (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out)
          realization.L
          (Fin composition.inner.source.extensionDegree → realization.L)).deltaMin from rfl,
    hadamardTreePathGame_deltaMin,
    composition.outerTree.treeShape_depth_eq (ConcreteR2OuterTuple realization tupleD) a_out]
  exact concreteR2_hadamardTreePath_deltaMin_le_innerThreshold
    realization hδ hδ1

/-- The §15 Hadamard value duality `φ : outer.targetDomain.Value ≃ ((Fin τ → L) →ₗ[L] L)`,
`φ(c)(y) = ∑ i, vecOf c i * y i` (the code item of Prop 18.4). It is the equivalence `φ` of the
proof of `concreteR2PerAoutSatDatum`. -/
noncomputable def concreteR2ValueEquiv
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) : by
      let := realization.fieldL
      exact composition.outer.targetDomain.Value ≃
        ((Fin composition.inner.source.extensionDegree → realization.L) →ₗ[realization.L]
          realization.L) := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  classical
  exact
    (FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).trans
      ((Equiv.ofBijective realization.vecOf
          ⟨realization.vecOf_injective, realization.vecOf_surjective⟩).trans
        ((Pi.basisFun realization.L
          (Fin composition.inner.source.extensionDegree)).constr realization.L).toEquiv)

/--
The node table of the tree prover derived from `C_A` on one composed edge `e` (Prop 18.4 item 1,
the assignment `σ₁` obtained from satisfaction). If `e` is satisfied under `(CA, CB)`, the value
at a node of depth below the tree depth is the inner node table supplied by
`section18_satisfiesEdgeUnder_sampledPathNodeValue` (chosen with `Classical.choose`; it agrees
with the inner evaluation along the sampled path), transported to `L` by
`inner_sourceDomain_eq_code`. Leaf-row nodes, and all nodes when `e` is not satisfied, get `0`.

The table is built from the satisfaction witness of the composed graph, not from an outer
assignment `σ`. It is the table answered by the tree prover `concreteR2TCAGame`. -/
noncomputable def chosenSatNodeValOrZero
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (CB : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).B →
      composition.inner.uniformStructure.SigmaB.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (node : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).Node) :
    realization.L := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  classical
  by_cases hSat :
      (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).SatisfiesEdgeUnder
        CA CB e
  · -- Satisfied edge: on prefix nodes, the inner node table of the satisfied edge, read in `L`;
    -- leaf-row nodes get `0`.
    by_cases hlt : node.1.1 <
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth
    · exact FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
        ((section18_satisfiesEdgeUnder_sampledPathNodeValue composition
          (ConcreteR2Geom realization hcard) tupleD CA CB e hSat).choose node)
    · exact 0
  · exact 0

/--
The tree prover `𝒯_CA` of the repeated game at the left endpoint of a composed edge `e`
(Prop 18.4 item 1): at every position `a_in` it answers the node table
`chosenSatNodeValOrZero … e`, independently of `a_in`. Acceptance under per-depth agreement with
a path prover is `concreteR2TCAGame_accepts_of_pathConsistent`. -/
noncomputable def concreteR2TCAGame
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (CB : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).B →
      composition.inner.uniformStructure.SigmaB.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD) :
    (concreteR2RepeatedGame realization hcard tupleD
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).TreeStrategy :=
  fun _a_in node =>
    chosenSatNodeValOrZero realization hcard tupleD CA CB e node

/--
The node table of the tree prover derived from `C_A` at the composed left vertex `(a_out, a_in)`
(Prop 18.4 item 1); it depends on the vertex only, not on an edge. If `CA (a_out, a_in)`
satisfies the composed graph's `sat` at `(a_out, a_in)`, a prefix node gets the value of the
witness node table (chosen with `Classical.choose`), transported to `L` by
`inner_sourceDomain_eq_code`, and a leaf-row node gets the path prover's leaf-row symbol: the
path functional `concreteR2PathAnswerOfInnerDecoded` of `msgOf (nodeCanonicalLeaf node)` at the
default outer point, evaluated at the coordinate `y(a_in)` (`concreteR2InnerLeftCoord`). If the
satisfaction fails, the value is `0`.

Because it depends on `(a_out, a_in)` only, the induced tree prover `concreteR2TCAGamePerAout` is
a strategy of the game `concreteR2RepeatedGame … a_out`. -/
noncomputable def chosenSatNodeValPerAout
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (a_out : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (msgOf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
        a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (a_in : composition.inner.uniformStructure.A)
    (node : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
      a_out).Node) :
    realization.L := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  classical
  by_cases hSat :
      (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).sat
        (a_out, a_in) (CA (a_out, a_in))
  · by_cases hlt : node.1.1 <
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).depth
    · exact FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
        (hSat.choose node)
    · -- Leaf row: the path prover's leaf-row functional for `msgOf (nodeCanonicalLeaf node)`,
      -- evaluated at `y(a_in)`, so that the leaf row agrees with
      -- `concreteR2PathStrategyRepeatedFam`.
      exact concreteR2PathAnswerOfInnerDecoded realization
        (msgOf ((composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
          a_out).nodeCanonicalLeaf node))
        (concreteR2DefaultOuterPoint realization)
        (concreteR2InnerLeftCoord realization hcard a_in)
  · exact 0

/--
The tree prover `𝒯_CA` of the repeated game at `a_out` (Prop 18.4 item 1): at position `a_in`
and node `node` it answers `chosenSatNodeValPerAout … a_out msgOf a_in node`. Unlike
`concreteR2TCAGame`, which depends on a composed edge, it is a strategy of the game
`concreteR2RepeatedGame … a_out` determined by `a_out` alone, so on the composed edges with
`left e.1 = a_out` the bad event is a function of the sampled (position, leaf) pair. This is what
the probability bound `concreteR2_perAout_conditional_eventProb_le_rep` uses. -/
noncomputable def concreteR2TCAGamePerAout
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (a_out : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (msgOf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
        a_out).Leaf →
      composition.inner.sourceDomain.Decoded) :
    (concreteR2RepeatedGame realization hcard tupleD a_out).TreeStrategy :=
  fun a_in node =>
    chosenSatNodeValPerAout realization hcard tupleD CA a_out msgOf a_in node

/-- The per-label path prover `𝒫_msgOf` of the repeated game at `a_out` (Prop 18.4 item 2, the
map `σ_{a_out,j}`). At leaf `ξ_out` and depth `h` it answers the path functional
`concreteR2PathAnswerOfInnerDecoded (msgOf ξ_out) p` of the inner-decoded message `msgOf ξ_out`,
at the outer path point `p = P_{a,ξ}(h)` for `h < outer.params.depth` and at `defaultPoint` on the
leaf row. It has the same values as `concreteR2PathStrategyGameOfInnerDecodedFam`, the
corresponding prover of `concreteR2HadamardGame`. -/
noncomputable def concreteR2PathStrategyRepeatedFam
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (a_out : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (msgOf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
        a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point) :
    (concreteR2RepeatedGame realization hcard tupleD a_out).PathStrategy := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  intro leaf h
  by_cases hh : h.1 < composition.outer.params.depth
  · exact concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf)
      (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD) a_out leaf
        ⟨h.1, hh⟩)
  · exact concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf) defaultPoint

/-- Acceptance of `𝒯_CA` in the repeated game, reduced to per-depth agreement (Prop 18.4 item 1;
the repeated-game analogue of `concreteR2TSat_accepts_of_pathConsistent`). Let
`i = (inner).left e.2` be the sampled position. If at every depth `h` the node table
`chosenSatNodeValOrZero … e` at `nodeAt leaf h` equals the encoded path answer
`encode (P leaf h) i = (P leaf h)(y i)`, then the Tree-Path verifier accepts the tree prover
`concreteR2TCAGame … e` and the path prover `P` at `(i, leaf)`. This is the definition of
`accepts`. -/
theorem concreteR2TCAGame_accepts_of_pathConsistent
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (CB : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).B →
      composition.inner.uniformStructure.SigmaB.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (P : (concreteR2RepeatedGame realization hcard tupleD
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).PathStrategy)
    (leaf : (concreteR2RepeatedGame realization hcard tupleD
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).Leaf)
    (hpc : ∀ h : Fin ((concreteR2RepeatedGame realization hcard tupleD
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth + 1),
      chosenSatNodeValOrZero realization hcard tupleD CA CB e
          ((concreteR2RepeatedGame realization hcard tupleD
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt leaf h)
        = (concreteR2RepeatedGame realization hcard tupleD
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).encode
            (P leaf h)
            ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left
              e.2)) :
    (concreteR2RepeatedGame realization hcard tupleD
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).accepts
      (concreteR2TCAGame realization hcard tupleD CA CB e)
      P
      ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left e.2)
      leaf := by
  intro h
  exact hpc h

/-- The path-slot reads-commitment property of a composed edge `e` (proof of Proposition 18.4; the
path-slot analogue of the vertex-slot identity `readBridge_ofConcreteRMHadCodewords`). At every
depth `h`, the node table `chosenSatNodeValOrZero … e` at the `h`-th node on the path to the
sampled leaf `section18TreePathLeafAt e.1` equals the encoded answer, at the sampled position
`(inner).left e.2`, of the path prover `concreteR2PathStrategyRepeatedFam … msgOf` (with the
default outer point). On a satisfied edge the left side is the inner evaluation along the
sampled path, so the property says that this evaluation is the Hadamard symbol of the read
message `msgOf (sampled leaf)`. It is the hypothesis of `concreteR2_goodEdge_accept`. -/
def Section18PathSlotReadsCommitment
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (CB : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).B →
      composition.inner.uniformStructure.SigmaB.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (msgOf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).Leaf →
      composition.inner.sourceDomain.Decoded) : Prop :=
  ∀ h : Fin ((concreteR2RepeatedGame realization hcard tupleD
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth + 1),
    chosenSatNodeValOrZero realization hcard tupleD CA CB e
        ((concreteR2RepeatedGame realization hcard tupleD
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
          (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) h)
      = (concreteR2RepeatedGame realization hcard tupleD
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).encode
          (concreteR2PathStrategyRepeatedFam realization hcard tupleD
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
            msgOf (concreteR2DefaultOuterPoint realization)
            (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) h)
          ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left
            e.2)

/-- Good-edge acceptance (proof of Proposition 18.4): if
`Section18PathSlotReadsCommitment … e msgOf` holds, the Tree-Path verifier of the repeated game
accepts the tree prover `concreteR2TCAGame … e` at the sampled position `(inner).left e.2` and the
path prover `concreteR2PathStrategyRepeatedFam … msgOf` at the sampled leaf
`section18TreePathLeafAt e.1`. It is `concreteR2TCAGame_accepts_of_pathConsistent` applied to
`hreads`. -/
theorem concreteR2_goodEdge_accept
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (CB : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).B →
      composition.inner.uniformStructure.SigmaB.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (msgOf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).Leaf →
      composition.inner.sourceDomain.Decoded)
    (hreads : Section18PathSlotReadsCommitment realization hcard tupleD CA CB e msgOf) :
    (concreteR2RepeatedGame realization hcard tupleD
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).accepts
      (concreteR2TCAGame realization hcard tupleD CA CB e)
      (concreteR2PathStrategyRepeatedFam realization hcard tupleD
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
        msgOf (concreteR2DefaultOuterPoint realization))
      ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left e.2)
      (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) :=
  concreteR2TCAGame_accepts_of_pathConsistent realization hcard tupleD CA CB e
    (concreteR2PathStrategyRepeatedFam realization hcard tupleD
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
      msgOf (concreteR2DefaultOuterPoint realization))
    (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1)
    hreads

/-- The path-slot reads-commitment property for the vertex-keyed tree prover (the analogue of
`Section18PathSlotReadsCommitment` for `chosenSatNodeValPerAout`). At every depth `h`, the node
table `chosenSatNodeValPerAout … (left e.1) msgOf ((inner).left e.2)` at the `h`-th node on the
path to the sampled leaf equals the encoded answer of the path prover
`concreteR2PathStrategyRepeatedFam … msgOf` at the sampled position `(inner).left e.2`. It is the
hypothesis of `concreteR2_goodEdge_accept_perAout`. -/
def Section18PathSlotReadsCommitmentPerAout
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (msgOf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).Leaf →
      composition.inner.sourceDomain.Decoded) : Prop :=
  ∀ h : Fin ((concreteR2RepeatedGame realization hcard tupleD
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth + 1),
    chosenSatNodeValPerAout realization hcard tupleD CA
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
        msgOf
        ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left e.2)
        ((concreteR2RepeatedGame realization hcard tupleD
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
          (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) h)
      = (concreteR2RepeatedGame realization hcard tupleD
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).encode
          (concreteR2PathStrategyRepeatedFam realization hcard tupleD
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
            msgOf (concreteR2DefaultOuterPoint realization)
            (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) h)
          ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left
            e.2)

/-- Good-edge acceptance for the vertex-keyed tree prover (proof of Proposition 18.4): if
`Section18PathSlotReadsCommitmentPerAout … e msgOf` holds, the Tree-Path verifier of
`concreteR2RepeatedGame … (left e.1)` accepts the tree prover
`concreteR2TCAGamePerAout … (left e.1) msgOf` at the sampled position `(inner).left e.2` and the
path prover `concreteR2PathStrategyRepeatedFam … msgOf` at the sampled leaf. This gives the
`accepts` conjunct of the bad event `concreteR2TargetUnexplainedRep` on such edges; the proof is
the definition of `accepts`. -/
theorem concreteR2_goodEdge_accept_perAout
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (msgOf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).Leaf →
      composition.inner.sourceDomain.Decoded)
    (hreads : Section18PathSlotReadsCommitmentPerAout realization hcard tupleD CA e msgOf) :
    (concreteR2RepeatedGame realization hcard tupleD
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).accepts
      (concreteR2TCAGamePerAout realization hcard tupleD CA
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
        msgOf)
      (concreteR2PathStrategyRepeatedFam realization hcard tupleD
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
        msgOf (concreteR2DefaultOuterPoint realization))
      ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left e.2)
      (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) :=
  fun h => hreads h

/-- The satisfaction condition of `chosenSatNodeValPerAout` at the vertex
`(left e.1, (inner).left e.2)` is the satisfaction of `CA` at the composed left endpoint `left e`
of `e`: the two vertices are equal by definition, so this holds by `Iff.rfl`. -/
theorem chosenSatNodeValPerAout_sat_iff_edgeSat
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD) :
    (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).sat
        ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1,
          (section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left e.2)
        (CA ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1,
          (section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left e.2))
      ↔ (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).sat
          ((section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).left e)
          (CA ((section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).left e)) :=
  Iff.rfl

/-- Inner-threshold admissibility for the repeated game: for `δ_min ≤ δ < 1`, the `deltaMin` of
`concreteR2RepeatedGame … a_out` is at most `section18InnerThreshold' composition δ`. The repeated
game has the same `deltaMin = 2·(1/|L|)^(1/2^depth)` as `concreteR2HadamardGame`
(`repeatedHadamardTreePathGame_deltaMin`), so after `treeShape_depth_eq` this is
`concreteR2_hadamardTreePath_deltaMin_le_innerThreshold`. It is the admissibility hypothesis of
the list extraction `proposition172_treePath_list_extraction` for the repeated game. -/
theorem concreteR2RepeatedGame_deltaMin_le
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (a_out : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) :
    (concreteR2RepeatedGame realization hcard tupleD a_out).deltaMin
      ≤ section18InnerThreshold' composition δ := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  rw [show (concreteR2RepeatedGame realization hcard tupleD a_out).deltaMin
      = 2 * Real.rpow (1 / (Fintype.card realization.L : ℝ))
          (1 / ((2 ^ (composition.outerTree.treeShape
              (ConcreteR2OuterTuple realization tupleD) a_out).depth : ℕ) : ℝ)) from rfl,
    composition.outerTree.treeShape_depth_eq (ConcreteR2OuterTuple realization tupleD) a_out]
  exact concreteR2_hadamardTreePath_deltaMin_le_innerThreshold realization hδ hδ1

/-- For `0 < δ < 1`, a list of node assignments of the repeated game at `a_out` whose length is at
most `listMax (section18InnerThreshold' composition δ)` has length at most
`section18TargetOuterListLen composition δ` (the repeated-game analogue of
`section18_satisfactionAssignments_length_le_targetOuterListLen`). The repeated game's `listMax`
is `2/δ'^(2^depth)` with depth `outer.params.depth` (`treeShape_depth_eq`), which
`section18_treePathListMax_le_targetOuterListLen` bounds. -/
theorem concreteR2RepeatedGame_length_le_targetOuterListLen
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (a_out : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    {assignments : List (concreteR2RepeatedGame realization hcard tupleD a_out).NodeAssignment}
    (hlen : (assignments.length : ℝ)
      ≤ (concreteR2RepeatedGame realization hcard tupleD a_out).listMax
          (section18InnerThreshold' composition δ)) :
    assignments.length ≤ section18TargetOuterListLen composition δ := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  have htree :
      (concreteR2RepeatedGame realization hcard tupleD a_out).listMax
          (section18InnerThreshold' composition δ)
        = 2 / (section18InnerThreshold' composition δ) ^
            (2 ^ composition.outer.params.depth : ℕ) := by
    rw [show (concreteR2RepeatedGame realization hcard tupleD a_out).listMax
          (section18InnerThreshold' composition δ)
        = 2 / (section18InnerThreshold' composition δ) ^
            (2 ^ (composition.outerTree.treeShape
              (ConcreteR2OuterTuple realization tupleD) a_out).depth : ℕ) from rfl,
      composition.outerTree.treeShape_depth_eq (ConcreteR2OuterTuple realization tupleD) a_out]
  have hreal : (assignments.length : ℝ) ≤ (section18TargetOuterListLen composition δ : ℝ) := by
    calc (assignments.length : ℝ)
        ≤ (concreteR2RepeatedGame realization hcard tupleD a_out).listMax
            (section18InnerThreshold' composition δ) := hlen
      _ = 2 / (section18InnerThreshold' composition δ) ^
            (2 ^ composition.outer.params.depth : ℕ) := htree
      _ ≤ (section18TargetOuterListLen composition δ : ℝ) :=
          section18_treePathListMax_le_targetOuterListLen composition hδ0 hδ1
  exact_mod_cast hreal

/-- The §17 list extraction for the repeated game (Proposition 17.2 as used in Prop 18.4(b); the
repeated-game analogue of `section18_satisfactionStep_targetIndexedReadout`). Let
`δ' = section18InnerThreshold' composition δ`. For `δ_min ≤ δ < 1`, any tree prover `T`, path
prover `P` and default assignment, there is a list of node assignments of
`concreteR2RepeatedGame … a_out` such that: its length is at most
`section18TargetOuterListLen composition δ` and, as a real number, at most
`2/δ'^(2^outer.params.depth)`; the `unexplainedAcceptProbability` of `T`, `P` and the list is
below `δ'`; and every leaf not unexplained by `P` has an index
`j0 < section18TargetOuterListLen composition δ` whose assignment (completed by the default)
agrees with `P` along the path to that leaf. -/
theorem concreteR2RepeatedGame_targetIndexedReadout
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (a_out : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (T : (concreteR2RepeatedGame realization hcard tupleD a_out).TreeStrategy)
    (P : (concreteR2RepeatedGame realization hcard tupleD a_out).PathStrategy)
    (default : (concreteR2RepeatedGame realization hcard tupleD a_out).NodeAssignment) :
    ∃ assignments : List (concreteR2RepeatedGame realization hcard tupleD a_out).NodeAssignment,
      assignments.length ≤ section18TargetOuterListLen composition δ ∧
      (assignments.length : ℝ)
          ≤ 2 / (section18InnerThreshold' composition δ) ^ (2 ^ composition.outer.params.depth : ℕ) ∧
        (concreteR2RepeatedGame realization hcard tupleD a_out).unexplainedAcceptProbability
          T P assignments < section18InnerThreshold' composition δ ∧
        ∀ leaf : (concreteR2RepeatedGame realization hcard tupleD a_out).Leaf,
          ¬ (concreteR2RepeatedGame realization hcard tupleD a_out).unexplainedBy
              P assignments leaf →
            ∃ j0 ∈ List.range (section18TargetOuterListLen composition δ),
              ∀ h : Fin ((concreteR2RepeatedGame realization hcard tupleD a_out).depth + 1),
                (concreteR2RepeatedGame realization hcard tupleD a_out).assignmentAtOrDefault
                    assignments default j0
                    ((concreteR2RepeatedGame realization hcard tupleD a_out).nodeAt leaf h) =
                  P leaf h := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  have hδ0 : 0 < δ :=
    lt_of_lt_of_le (section18ComposedQuality composition).deltaMin_pos hδ
  obtain ⟨assignments, hLenReal, hUnexplained⟩ :=
    proposition172_treePath_list_extraction
      (concreteR2RepeatedGame realization hcard tupleD a_out)
      (concreteR2RepeatedGame_deltaMin_le realization hcard tupleD hδ hδ1 a_out)
      (section18InnerThreshold'_lt_one composition hδ0 hδ1) T P
  have hLen : assignments.length ≤ section18TargetOuterListLen composition δ :=
    concreteR2RepeatedGame_length_le_targetOuterListLen realization hcard tupleD hδ0 hδ1 a_out
      hLenReal
  have hreal :
      (assignments.length : ℝ)
        ≤ 2 / (section18InnerThreshold' composition δ) ^
            (2 ^ composition.outer.params.depth : ℕ) := by
    refine le_trans hLenReal (le_of_eq ?_)
    rw [show (concreteR2RepeatedGame realization hcard tupleD a_out).listMax
          (section18InnerThreshold' composition δ)
        = 2 / (section18InnerThreshold' composition δ) ^
            (2 ^ (composition.outerTree.treeShape
              (ConcreteR2OuterTuple realization tupleD) a_out).depth : ℕ) from rfl,
      composition.outerTree.treeShape_depth_eq (ConcreteR2OuterTuple realization tupleD) a_out]
  refine ⟨assignments, hLen, hreal, hUnexplained, fun leaf hExplained => ?_⟩
  exact TreePathGame.exists_bounded_index_value_of_not_unexplained
    (G := concreteR2RepeatedGame realization hcard tupleD a_out) (P := P)
    (assignments := assignments) (leaf := leaf) default hLen hExplained

/-- The §17 list extraction for the repeated game with the explained index bounded by the list
length. As `concreteR2RepeatedGame_targetIndexedReadout`, but without the bound by
`section18TargetOuterListLen`, and with the explained index satisfying `j0 < assignments.length`.
An index below the list length together with the real bound
`assignments.length ≤ 2/δ'^(2^depth)` is the form the two-index flattening
`j0 = jrep · l'_in + jcand` of `concreteR2_flattenFits` takes. -/
theorem concreteR2RepeatedGame_targetIndexedReadout_tight
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (a_out : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (T : (concreteR2RepeatedGame realization hcard tupleD a_out).TreeStrategy)
    (P : (concreteR2RepeatedGame realization hcard tupleD a_out).PathStrategy)
    (default : (concreteR2RepeatedGame realization hcard tupleD a_out).NodeAssignment) :
    ∃ assignments : List (concreteR2RepeatedGame realization hcard tupleD a_out).NodeAssignment,
      (assignments.length : ℝ)
          ≤ 2 / (section18InnerThreshold' composition δ) ^ (2 ^ composition.outer.params.depth : ℕ) ∧
        (concreteR2RepeatedGame realization hcard tupleD a_out).unexplainedAcceptProbability
          T P assignments < section18InnerThreshold' composition δ ∧
        ∀ leaf : (concreteR2RepeatedGame realization hcard tupleD a_out).Leaf,
          ¬ (concreteR2RepeatedGame realization hcard tupleD a_out).unexplainedBy
              P assignments leaf →
            ∃ j0 ∈ List.range assignments.length,
              ∀ h : Fin ((concreteR2RepeatedGame realization hcard tupleD a_out).depth + 1),
                (concreteR2RepeatedGame realization hcard tupleD a_out).assignmentAtOrDefault
                    assignments default j0
                    ((concreteR2RepeatedGame realization hcard tupleD a_out).nodeAt leaf h) =
                  P leaf h := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  have hδ0 : 0 < δ :=
    lt_of_lt_of_le (section18ComposedQuality composition).deltaMin_pos hδ
  obtain ⟨assignments, hLenReal, hUnexplained⟩ :=
    proposition172_treePath_list_extraction
      (concreteR2RepeatedGame realization hcard tupleD a_out)
      (concreteR2RepeatedGame_deltaMin_le realization hcard tupleD hδ hδ1 a_out)
      (section18InnerThreshold'_lt_one composition hδ0 hδ1) T P
  -- The real list bound `length ≤ listMax = 2/din^(2^depth)` after `treeShape_depth_eq`.
  have hreal :
      (assignments.length : ℝ)
        ≤ 2 / (section18InnerThreshold' composition δ) ^
            (2 ^ composition.outer.params.depth : ℕ) := by
    refine le_trans hLenReal (le_of_eq ?_)
    rw [show (concreteR2RepeatedGame realization hcard tupleD a_out).listMax
          (section18InnerThreshold' composition δ)
        = 2 / (section18InnerThreshold' composition δ) ^
            (2 ^ (composition.outerTree.treeShape
              (ConcreteR2OuterTuple realization tupleD) a_out).depth : ℕ) from rfl,
      composition.outerTree.treeShape_depth_eq (ConcreteR2OuterTuple realization tupleD) a_out]
  refine ⟨assignments, hreal, hUnexplained, fun leaf hExplained => ?_⟩
  exact TreePathGame.exists_bounded_index_value_of_not_unexplained
    (G := concreteR2RepeatedGame realization hcard tupleD a_out) (P := P)
    (assignments := assignments) (leaf := leaf) default (le_refl _) hExplained

/-- The selection relation of the per-label outer-target messages in the case
`σ_{a_out,j,ι}(ξ_out) := σ_{a_out,j}(ξ_out)` of the proof of Proposition 18.4, for the path
prover `concreteR2PathStrategyGameOfInnerDecoded … dflt` that commits the single inner-decoded
message `dflt` at every leaf: for every `ω`, the only selected outer-target message is
`concreteInnerMsgToOuterTarget dflt`. -/
noncomputable def concreteR2Selected
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (dflt : composition.inner.sourceDomain.Decoded) :
    composition.outerTree.Omega → composition.outer.targetDomain.Decoded → Prop :=
  fun _ω f => f = realization.concreteInnerMsgToOuterTarget dflt

/-- **Conditional card-ratio from a subtype `eventProb` bound** (for the
§18 fiber reduction).  If the `eventProb` of `U ∘ val` over the conditional sample space
`{ω // f ω = b}` is at most `thr`, then the joint fiber card `card{ω // f ω = b ∧ U ω}` is at
most `thr · card{ω // f ω = b}`.  Reassociates the `(f = b ∧ U)` subtype as a subtype of
`{ω // f ω = b}` and clears the (possibly zero) denominator. -/
theorem cardRatio_le_of_conditional_eventProb_le {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    (f : Ω → β) (U : Ω → Prop) (b : β) {thr : ℝ}
    (h : @Probability.eventProb {ω : Ω // f ω = b} (Subtype.fintype _)
        (fun x => U x.1) ≤ thr) :
    letI : DecidablePred U := Classical.decPred U
    (Fintype.card {ω : Ω // f ω = b ∧ U ω} : ℝ)
      ≤ thr * (Fintype.card {ω : Ω // f ω = b} : ℝ) := by
  classical
  let : Fintype {ω : Ω // f ω = b} := Subtype.fintype _
  -- Reassociate the joint subtype as a subtype of the conditional space.
  have hcong : Fintype.card {ω : Ω // f ω = b ∧ U ω}
      = Fintype.card {x : {ω : Ω // f ω = b} // U x.1} :=
    Fintype.card_congr
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
  rw [hcong]
  rw [Probability.eventProb_eq_filter_card_div] at h
  rw [show Fintype.card {x : {ω : Ω // f ω = b} // U x.1}
      = (@Finset.filter {ω : Ω // f ω = b} (fun x => U x.1) (Classical.decPred _)
          Finset.univ).card from by
    rw [Fintype.card_subtype]]
  rcases Nat.eq_zero_or_pos (Fintype.card {ω : Ω // f ω = b}) with hz | hz
  · rw [hz]
    have : (@Finset.filter {ω : Ω // f ω = b} (fun x => U x.1) (Classical.decPred _)
        Finset.univ).card = 0 := by
      have hle := Finset.card_filter_le (Finset.univ) (fun x : {ω : Ω // f ω = b} => U x.1)
      rw [Finset.card_univ, hz] at hle
      omega
    rw [this]; simp
  · have hzR : (0 : ℝ) < (Fintype.card {ω : Ω // f ω = b} : ℝ) := by exact_mod_cast hz
    rw [div_le_iff₀ hzR] at h
    exact h

open Classical in
/-- Within-leaf-fiber marginal of the inner left vertex (the analogue of
`section18_composedLeafFiber_positionMarginal` for the repeated game, whose positions are the
inner left vertices `A_in`). Among the composed edges with `left e.1 = a_out` whose sampled leaf
is `ℓ`, the probability that the inner left vertex `(inner).left e.2` satisfies `P` is at most
the uniform probability of `P` on `A_in`. The proof writes this fiber as a `Σ` over the outer
edges with sampled leaf `ℓ` and averages the inner-left marginals `section18_innerLeftMarginal`. -/
theorem section18_composedLeafFiber_innerLeftMarginal
    (composition : Section18CompositionInput) (geom : Section18Geometry composition)
    (tupleD : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (composition.outer.instanceOf (geom.outerTuple composition tupleD)).evalGraph.graph.A)
    (ℓ : (composition.outerTree.treeShape (geom.outerTuple composition tupleD) a_out).Leaf)
    (P : composition.inner.uniformStructure.A → Prop) [DecidablePred P] :
    let : Fintype (section18ComposedEdge composition geom tupleD) :=
      (section18ComposedGraph composition geom tupleD).fintypeEdge
    let : DecidableEq (composition.outerTree.treeShape (geom.outerTuple composition tupleD)
        a_out).Leaf :=
      Classical.decEq _
    @Probability.eventProb {x : {e : section18ComposedEdge composition geom tupleD //
          (composition.outer.instanceOf (geom.outerTuple composition tupleD)).evalGraph.graph.left
            e.1 = a_out} //
          section18ComposedLeafSample composition geom tupleD a_out x = ℓ}
        (Subtype.fintype _)
        (fun x => P ((section18InnerInstance composition geom tupleD x.1.1.1).left x.1.1.2))
      ≤ Probability.eventProb P := by
  classical
  let : ∀ e_out : (composition.outer.instanceOf
        (geom.outerTuple composition tupleD)).evalGraph.graph.Edge,
      Fintype (section18InnerInstance composition geom tupleD e_out).Edge :=
    fun e_out => (section18InnerInstance composition geom tupleD e_out).fintypeEdge
  let : Fintype (section18ComposedEdge composition geom tupleD) :=
    (section18ComposedGraph composition geom tupleD).fintypeEdge
  let J := {e_out : {e : (composition.outer.instanceOf
          (geom.outerTuple composition tupleD)).evalGraph.graph.Edge //
        (composition.outer.instanceOf (geom.outerTuple composition tupleD)).evalGraph.graph.left
          e = a_out} //
      composition.outerTree.omegaToLeaf (geom.outerTuple composition tupleD) a_out
        (geom.readerOmega (geom.outerTuple composition tupleD)
          ((composition.outer.instanceOf (geom.outerTuple composition tupleD)).evalGraph.graph.label
            e_out.1))
        = ℓ}
  let E : {x : {e : section18ComposedEdge composition geom tupleD //
        (composition.outer.instanceOf (geom.outerTuple composition tupleD)).evalGraph.graph.left
          e.1 = a_out} //
        section18ComposedLeafSample composition geom tupleD a_out x = ℓ}
      ≃ Σ eo : J, (section18InnerInstance composition geom tupleD eo.1.1).Edge :=
    { toFun := fun x => ⟨⟨⟨x.1.1.1, x.1.2⟩, x.2⟩, x.1.1.2⟩
      invFun := fun s => ⟨⟨⟨s.1.1.1, s.2⟩, s.1.1.2⟩, s.1.2⟩
      left_inv := fun x => rfl
      right_inv := fun s => rfl }
  intro _
  refine le_of_eq_of_le (Probability.eventProb_equiv E
    (fun x => P ((section18InnerInstance composition geom tupleD x.1.1.1).left x.1.1.2))
    (fun s : Σ eo : J, (section18InnerInstance composition geom tupleD eo.1.1).Edge =>
      P ((section18InnerInstance composition geom tupleD s.1.1.1).left s.2))
    (fun x => Iff.rfl)) ?_
  refine section18_eventProb_sigma_le_of_fiber
    (Bad := fun s : Σ eo : J, (section18InnerInstance composition geom tupleD eo.1.1).Edge =>
      P ((section18InnerInstance composition geom tupleD s.1.1.1).left s.2))
    (Probability.eventProb_nonneg P) (fun eo => ?_)
  exact section18_innerLeftMarginal composition geom tupleD eo.1.1 P

/-- Joint marginal of the inner left vertex and the leaf (the analogue of
`section18_jointPositionLeafMarginal` for the repeated game). Over the composed edges with
`left e.1 = a_out`, the probability of a predicate `Q` of the inner left vertex
`(inner).left e.2` and the sampled leaf is at most the uniform probability of `Q` on
`A_in × Leaf`, the sample space of the repeated game's `unexplainedAcceptProbability`. The proof
averages over the leaf fibers (all of the same size) and applies
`section18_composedLeafFiber_innerLeftMarginal` in each. -/
theorem section18_jointInnerLeftLeafMarginal
    (composition : Section18CompositionInput) (geom : Section18Geometry composition)
    (tupleD : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      geom.composedDomain.Point)
    (a_out : (composition.outer.instanceOf (geom.outerTuple composition tupleD)).evalGraph.graph.A)
    (Q : composition.inner.uniformStructure.A →
        (composition.outerTree.treeShape (geom.outerTuple composition tupleD) a_out).Leaf → Prop)
    [∀ p, DecidablePred (Q p)] :
    let : Fintype (section18ComposedEdge composition geom tupleD) :=
      (section18ComposedGraph composition geom tupleD).fintypeEdge
    @Probability.eventProb {e : section18ComposedEdge composition geom tupleD //
          (composition.outer.instanceOf (geom.outerTuple composition tupleD)).evalGraph.graph.left
            e.1 = a_out}
        (Subtype.fintype _)
        (fun x => Q ((section18InnerInstance composition geom tupleD x.1.1).left x.1.2)
          (section18ComposedLeafSample composition geom tupleD a_out x))
      ≤ @Probability.eventProb
          (composition.inner.uniformStructure.A ×
            (composition.outerTree.treeShape (geom.outerTuple composition tupleD) a_out).Leaf)
          inferInstance (fun s => Q s.1 s.2) := by
  classical
  let : Fintype (section18ComposedEdge composition geom tupleD) :=
    (section18ComposedGraph composition geom tupleD).fintypeEdge
  let : DecidableEq (composition.outerTree.treeShape (geom.outerTuple composition tupleD)
      a_out).Leaf :=
    Classical.decEq _
  -- (1) Split off the leaf coordinate using the constant leaf fibers.
  refine le_trans
    (section18_eventProb_le_avg_fiber
      (sample := section18ComposedLeafSample composition geom tupleD a_out)
      (N := composition.outerTree.outLabelMultiplicity *
        (Fintype.card composition.inner.uniformStructure.A * composition.inner.params.degLeft))
      (section18_composedLeafFiber_card composition geom tupleD a_out)
      (E := fun x => Q ((section18InnerInstance composition geom tupleD x.1.1).left x.1.2)
        (section18ComposedLeafSample composition geom tupleD a_out x))
      (g := fun ℓ => Probability.eventProb (fun p => Q p ℓ))
      (fun ℓ => ?_)) ?_
  · -- (2) Within a leaf fiber: the inner-left marginal bound.
    refine le_trans (le_of_eq ?_)
      (section18_composedLeafFiber_innerLeftMarginal composition geom tupleD a_out ℓ
        (fun p => Q p ℓ))
    refine Probability.eventProb_equiv (Equiv.refl _) _ _ (fun ω => ?_)
    simp only [Equiv.refl_apply]
    rw [ω.2]
  · -- (3) the leaf-average of the per-leaf A_in eventProb is the product eventProb.
    refine le_of_eq ?_
    have hfibcard : ∀ ℓ : (composition.outerTree.treeShape (geom.outerTuple composition tupleD)
          a_out).Leaf,
        Fintype.card {s : composition.inner.uniformStructure.A ×
            (composition.outerTree.treeShape (geom.outerTuple composition tupleD) a_out).Leaf //
            s.2 = ℓ}
          = Fintype.card composition.inner.uniformStructure.A :=
      fun ℓ => Fintype.card_congr
        { toFun := fun s => s.1.1
          invFun := fun p => ⟨(p, ℓ), rfl⟩
          left_inv := by rintro ⟨⟨p, ℓ'⟩, (rfl : ℓ' = ℓ)⟩; rfl
          right_inv := fun p => rfl }
    rw [section18_eventProb_eq_avg_fiber
      (Ω := composition.inner.uniformStructure.A ×
        (composition.outerTree.treeShape (geom.outerTuple composition tupleD) a_out).Leaf)
      (Point := (composition.outerTree.treeShape (geom.outerTuple composition tupleD) a_out).Leaf)
      (fun s => s.2) (Fintype.card composition.inner.uniformStructure.A) hfibcard
      (fun s => Q s.1 s.2)]
    refine congrArg (fun f => Probability.avg f) ?_
    funext ℓ
    exact (Probability.eventProb_equiv
        (Ω := composition.inner.uniformStructure.A)
        (Ω' := {s : composition.inner.uniformStructure.A ×
          (composition.outerTree.treeShape (geom.outerTuple composition tupleD) a_out).Leaf //
          s.2 = ℓ})
        { toFun := fun p => ⟨(p, ℓ), rfl⟩
          invFun := fun s => s.1.1
          left_inv := fun p => rfl
          right_inv := by rintro ⟨⟨p, ℓ'⟩, (rfl : ℓ' = ℓ)⟩; rfl }
        (fun p => Q p ℓ)
        (fun s => Q s.1.1 s.1.2)
        (fun p => by rfl))

/-! ## The unexplained event of the repeated game and its probability bound

The bad event `concreteR2TargetUnexplainedRep` of a composed edge `e` says: at `a_out = left e.1`,
the repeated-game verifier accepts the tree prover `concreteR2TCAGamePerAout` and the path prover
`concreteR2PathStrategyRepeatedFam` at the sampled position `(inner).left e.2` and the sampled
leaf, and that leaf is unexplained by the §17 list `concreteR2AssignmentsRep`. Both provers depend
on `a_out` only, so on the edges with `left e.1 = a_out` the event is a predicate of the pair
(inner left vertex, leaf), and `section18_jointInnerLeftLeafMarginal` bounds its probability by
the game's `unexplainedAcceptProbability`, which is below the threshold. On an edge with the
reads-commitment property the `accepts` conjunct holds (`concreteR2_goodEdge_accept_perAout`), so
outside the bad event the sampled leaf is explained. -/

/-- The §17 node-assignment list of the repeated game at `a_out`: the list given by
`concreteR2RepeatedGame_targetIndexedReadout` for the tree prover
`concreteR2TCAGamePerAout … a_out (msgOf a_out)`, the path prover
`concreteR2PathStrategyRepeatedFam … a_out (msgOf a_out)` at the default outer point, and the zero
default assignment. -/
noncomputable def concreteR2AssignmentsRep
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (a_out : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) :
    List (concreteR2RepeatedGame realization hcard tupleD a_out).NodeAssignment := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  exact
    (concreteR2RepeatedGame_targetIndexedReadout realization hcard tupleD hδ hδ1 a_out
      (concreteR2TCAGamePerAout realization hcard tupleD CA a_out (msgOf a_out))
      (concreteR2PathStrategyRepeatedFam realization hcard tupleD a_out (msgOf a_out)
        (concreteR2DefaultOuterPoint realization))
      (fun _ => (0 : (Fin composition.inner.source.extensionDegree → realization.L)
        →ₗ[realization.L] realization.L))).choose

/-- The Tree-Path bad event of a composed edge `e` (Prop 18.4(b)): in the repeated game at
`a_out = left e.1`, the verifier accepts the tree prover `concreteR2TCAGamePerAout … (msgOf a_out)`
and the path prover `concreteR2PathStrategyRepeatedFam … (msgOf a_out)` at the sampled position
`(inner).left e.2` and the sampled leaf `section18TreePathLeafAt e.1`, and that leaf is
unexplained by the list `concreteR2AssignmentsRep … a_out`. -/
noncomputable def concreteR2TargetUnexplainedRep
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD) : Prop := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  exact
    (concreteR2RepeatedGame realization hcard tupleD
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).accepts
        (concreteR2TCAGamePerAout realization hcard tupleD CA
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          (msgOf ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)))
        (concreteR2PathStrategyRepeatedFam realization hcard tupleD
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          (msgOf ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
          (concreteR2DefaultOuterPoint realization))
        ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left e.2)
        (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) ∧
      (concreteR2RepeatedGame realization hcard tupleD
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).unexplainedBy
        (concreteR2PathStrategyRepeatedFam realization hcard tupleD
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          (msgOf ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
          (concreteR2DefaultOuterPoint realization))
        (concreteR2AssignmentsRep realization hcard tupleD hδ hδ1 CA msgOf
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
        (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1)

/-- The repeated game at `a_out` has `unexplainedAcceptProbability` below
`section18InnerThreshold' composition δ` for the provers `concreteR2TCAGamePerAout` and
`concreteR2PathStrategyRepeatedFam` and the list `concreteR2AssignmentsRep` extracted against
them (the third conclusion of `concreteR2RepeatedGame_targetIndexedReadout`). -/
theorem concreteR2_perAout_readout_lt_rep
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (a_out : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) :
    let := realization.fieldL
    let := realization.fintypeL
    let := realization.decEqL
    let := concreteR2LinFintype realization
    (concreteR2RepeatedGame realization hcard tupleD a_out).unexplainedAcceptProbability
        (concreteR2TCAGamePerAout realization hcard tupleD CA a_out (msgOf a_out))
        (concreteR2PathStrategyRepeatedFam realization hcard tupleD a_out (msgOf a_out)
          (concreteR2DefaultOuterPoint realization))
        (concreteR2AssignmentsRep realization hcard tupleD hδ hδ1 CA msgOf a_out)
      < section18InnerThreshold' composition δ := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  exact (concreteR2RepeatedGame_targetIndexedReadout realization hcard tupleD hδ hδ1 a_out
    (concreteR2TCAGamePerAout realization hcard tupleD CA a_out (msgOf a_out))
    (concreteR2PathStrategyRepeatedFam realization hcard tupleD a_out (msgOf a_out)
      (concreteR2DefaultOuterPoint realization))
    (fun _ => (0 : (Fin composition.inner.source.extensionDegree → realization.L)
      →ₗ[realization.L] realization.L))).choose_spec.2.2.1

/-- On a composed edge `e` with `left e.1 = a_out`, the bad event
`concreteR2TargetUnexplainedRep … e` is the event of the game `concreteR2RepeatedGame … a_out` at
the position `(inner).left e.2` and the leaf `section18ComposedLeafSample … ⟨e, he⟩`. -/
theorem concreteR2TargetUnexplainedRep_perAout_iff
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (a_out : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (he : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1 = a_out) :
    let := realization.fieldL
    let := realization.fintypeL
    let := realization.decEqL
    let := concreteR2LinFintype realization
    concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf e ↔
      ((concreteR2RepeatedGame realization hcard tupleD a_out).accepts
          (concreteR2TCAGamePerAout realization hcard tupleD CA a_out (msgOf a_out))
          (concreteR2PathStrategyRepeatedFam realization hcard tupleD a_out (msgOf a_out)
            (concreteR2DefaultOuterPoint realization))
          ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left e.2)
          (section18ComposedLeafSample composition (ConcreteR2Geom realization hcard) tupleD a_out
            ⟨e, he⟩) ∧
        (concreteR2RepeatedGame realization hcard tupleD a_out).unexplainedBy
          (concreteR2PathStrategyRepeatedFam realization hcard tupleD a_out (msgOf a_out)
            (concreteR2DefaultOuterPoint realization))
          (concreteR2AssignmentsRep realization hcard tupleD hδ hδ1 CA msgOf a_out)
          (section18ComposedLeafSample composition (ConcreteR2Geom realization hcard) tupleD a_out
            ⟨e, he⟩)) := by
  subst he
  exact Iff.rfl

open Classical in
/-- On the composed edges with `left e.1 = a_out`, the bad event `concreteR2TargetUnexplainedRep`
has probability at most `section18InnerThreshold' composition δ`. By
`concreteR2TargetUnexplainedRep_perAout_iff` the event is a predicate of the pair (inner left
vertex, leaf), so `section18_jointInnerLeftLeafMarginal` bounds its probability by the game's
`unexplainedAcceptProbability` over `A_in × Leaf`, which is below the threshold by
`concreteR2_perAout_readout_lt_rep`. -/
theorem concreteR2_perAout_conditional_eventProb_le_rep
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (a_out : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) :
    letI := (section18ComposedGraph composition
      (ConcreteR2Geom realization hcard) tupleD).fintypeEdge
    @Probability.eventProb {e : (section18ComposedGraph composition
          (ConcreteR2Geom realization hcard) tupleD).Edge //
        (composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1 = a_out}
        (Subtype.fintype _)
        (fun x => concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf x.1)
      ≤ section18InnerThreshold' composition δ := by
  classical
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  let := (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).fintypeEdge
  set T_a := concreteR2TCAGamePerAout realization hcard tupleD CA a_out (msgOf a_out) with hTa
  set P_a := concreteR2PathStrategyRepeatedFam realization hcard tupleD a_out (msgOf a_out)
    (concreteR2DefaultOuterPoint realization) with hPa
  set A_a := concreteR2AssignmentsRep realization hcard tupleD hδ hδ1 CA msgOf a_out with hAa
  set Q : composition.inner.uniformStructure.A →
      (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf → Prop :=
    fun p ℓ => (concreteR2RepeatedGame realization hcard tupleD a_out).accepts T_a P_a p ℓ ∧
      (concreteR2RepeatedGame realization hcard tupleD a_out).unexplainedBy P_a A_a ℓ with hQ
  rw [Probability.eventProb_equiv (Equiv.refl {e : (section18ComposedGraph composition
          (ConcreteR2Geom realization hcard) tupleD).Edge //
        (composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1 = a_out})
      (fun x => concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf x.1)
      (fun x => Q ((section18InnerInstance composition (ConcreteR2Geom realization hcard)
          tupleD x.1.1).left x.1.2)
        (section18ComposedLeafSample composition (ConcreteR2Geom realization hcard) tupleD a_out
          ⟨x.1, x.2⟩))
      (fun x => by
        exact concreteR2TargetUnexplainedRep_perAout_iff realization hcard tupleD hδ hδ1 CA msgOf
          a_out x.1 x.2)]
  refine le_trans (section18_jointInnerLeftLeafMarginal composition
    (ConcreteR2Geom realization hcard) tupleD a_out Q) ?_
  exact le_of_lt
    (concreteR2_perAout_readout_lt_rep realization hcard tupleD hδ hδ1 CA msgOf a_out)

open Classical in
/-- Counting form of `concreteR2_perAout_conditional_eventProb_le_rep`: the number of composed edges
with `left e.1 = a_out` in the bad event is at most `section18InnerThreshold' composition δ` times
the number of composed edges with `left e.1 = a_out` (by
`cardRatio_le_of_conditional_eventProb_le`). -/
theorem concreteR2_perAout_conditional_le_rep
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (a_out : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) :
    let _ := (section18ComposedGraph composition
      (ConcreteR2Geom realization hcard) tupleD).fintypeEdge
    (Fintype.card {e : (section18ComposedGraph composition
          (ConcreteR2Geom realization hcard) tupleD).Edge //
        (composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1 = a_out ∧
          concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf e} : ℝ)
      ≤ section18InnerThreshold' composition δ *
        (Fintype.card {e : (section18ComposedGraph composition
            (ConcreteR2Geom realization hcard) tupleD).Edge //
          (composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1 = a_out} : ℝ) := by
  classical
  let _ := (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).fintypeEdge
  have h := cardRatio_le_of_conditional_eventProb_le
    (f := fun e : (section18ComposedGraph composition
        (ConcreteR2Geom realization hcard) tupleD).Edge =>
      (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
    (U := concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf)
    (b := a_out)
    (concreteR2_perAout_conditional_eventProb_le_rep realization hcard tupleD hδ hδ1 CA msgOf a_out)
  convert h using 2
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

/-- Over all composed edges, the bad event `concreteR2TargetUnexplainedRep` has probability at most
`section18InnerThreshold' composition δ`: `Probability.eventProb_le_of_fiber_card_bound` over the
fibers of the outer left vertex, with the per-fiber bound
`concreteR2_perAout_conditional_le_rep`. -/
theorem concreteR2_unexplainedLeaf_eventProb_le_rep
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded) :
    @Probability.eventProb (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).Edge
        (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).fintypeEdge
        (concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf)
      ≤ section18InnerThreshold' composition δ := by
  classical
  let := (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).fintypeEdge
  have hδ0 : 0 < δ :=
    lt_of_lt_of_le (section18ComposedQuality composition).deltaMin_pos hδ
  have hThr0 : 0 ≤ section18InnerThreshold' composition δ :=
    le_of_lt (section18InnerThreshold'_pos composition hδ0)
  refine @Probability.eventProb_le_of_fiber_card_bound _ _ _ _ _
    (fun e : (section18ComposedGraph composition
        (ConcreteR2Geom realization hcard) tupleD).Edge =>
      (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
    (concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf)
    (Classical.decPred _) _ hThr0 (fun a_out => ?_)
  have h := concreteR2_perAout_conditional_le_rep realization hcard tupleD hδ hδ1 CA msgOf a_out
  convert h using 2
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

/-- Prop 18.4(b): for `δ_min ≤ δ < 1`, the bad event `concreteR2TargetUnexplainedRep` has
probability at most `δ` over the composed edges. This follows from
`concreteR2_unexplainedLeaf_eventProb_le_rep` and `section18InnerThreshold' composition δ ≤ δ`. -/
theorem concreteR2TargetUnexplainedRep_bound
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded) :
    @Probability.eventProb (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).Edge
        (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).fintypeEdge
        (concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf) ≤ δ := by
  classical
  have hδ0 : 0 < δ :=
    lt_of_lt_of_le (section18ComposedQuality composition).deltaMin_pos hδ
  have hthr : section18InnerThreshold' composition δ ≤ δ := by
    unfold section18InnerThreshold'
    exact div_le_self (le_of_lt hδ0)
      (by have := Nat.cast_nonneg (α := ℝ) (section18ProjLenBoundGlobal composition δ); linarith)
  exact le_trans
    (concreteR2_unexplainedLeaf_eventProb_le_rep realization hcard tupleD hδ hδ1 CA msgOf) hthr

/-- Outside the bad event the sampled leaf is explained (proof of Proposition 18.4). If the
composed edge `e` has the reads-commitment property `Section18PathSlotReadsCommitmentPerAout` and
is not in the event `concreteR2TargetUnexplainedRep`, then the sampled leaf is not unexplained by
the list `concreteR2AssignmentsRep … (left e.1)`: the `accepts` conjunct of the event holds by
`concreteR2_goodEdge_accept_perAout`. -/
theorem concreteR2_explained_of_not_targetUnexplainedRep
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (hreads : Section18PathSlotReadsCommitmentPerAout realization hcard tupleD CA e
      (msgOf ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)))
    (hNot : ¬ concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf e) :
    ¬ (concreteR2RepeatedGame realization hcard tupleD
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).unexplainedBy
        (concreteR2PathStrategyRepeatedFam realization hcard tupleD
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          (msgOf ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
          (concreteR2DefaultOuterPoint realization))
        (concreteR2AssignmentsRep realization hcard tupleD hδ hδ1 CA msgOf
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
        (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) := by
  intro hun
  exact hNot
    ⟨concreteR2_goodEdge_accept_perAout realization hcard tupleD CA e
        (msgOf ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)) hreads,
      hun⟩

/-- The explained-index readout: under the hypotheses of
`concreteR2_explained_of_not_targetUnexplainedRep`, there is an index
`j0 < section18TargetOuterListLen composition δ` whose node assignment in `concreteR2AssignmentsRep`
(completed by the zero assignment) agrees at every depth along the sampled leaf with the path
prover `concreteR2PathStrategyRepeatedFam`. It is the last conclusion of
`concreteR2RepeatedGame_targetIndexedReadout`, applied to the sampled leaf. -/
theorem concreteR2_explainedIndexRep
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (hreads : Section18PathSlotReadsCommitmentPerAout realization hcard tupleD CA e
      (msgOf ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)))
    (hNot : ¬ concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf e) :
    let := realization.fieldL
    let := realization.fintypeL
    let := realization.decEqL
    let := concreteR2LinFintype realization
    ∃ j0 ∈ List.range (section18TargetOuterListLen composition δ),
      ∀ h : Fin ((concreteR2RepeatedGame realization hcard tupleD
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth + 1),
        (concreteR2RepeatedGame realization hcard tupleD
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).assignmentAtOrDefault
            (concreteR2AssignmentsRep realization hcard tupleD hδ hδ1 CA msgOf
              ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
            (fun _ => (0 : (Fin composition.inner.source.extensionDegree → realization.L)
              →ₗ[realization.L] realization.L)) j0
            ((concreteR2RepeatedGame realization hcard tupleD
              ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
              (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) h) =
          concreteR2PathStrategyRepeatedFam realization hcard tupleD
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
            (msgOf ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
            (concreteR2DefaultOuterPoint realization)
            (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) h := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  have hExplained := concreteR2_explained_of_not_targetUnexplainedRep realization hcard tupleD
    hδ hδ1 CA msgOf e hreads hNot
  exact (concreteR2RepeatedGame_targetIndexedReadout realization hcard tupleD hδ hδ1
    ((composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
    (concreteR2TCAGamePerAout realization hcard tupleD CA
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
      (msgOf ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)))
    (concreteR2PathStrategyRepeatedFam realization hcard tupleD
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
      (msgOf ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
      (concreteR2DefaultOuterPoint realization))
    (fun _ => (0 : (Fin composition.inner.source.extensionDegree → realization.L)
      →ₗ[realization.L] realization.L))).choose_spec.2.2.2
    (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1)
    hExplained

/-- The list `concreteR2AssignmentsRep … a_out` has length at most `2/δ'^(2^outer.params.depth)` as
a real number, where `δ' = section18InnerThreshold' composition δ` (the second conclusion of
`concreteR2RepeatedGame_targetIndexedReadout`). The two-index flattening `concreteR2_flattenFits`
uses this bound rather than the bound by `section18TargetOuterListLen`. -/
theorem concreteR2AssignmentsRep_length_le_real
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (a_out : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) :
    ((concreteR2AssignmentsRep realization hcard tupleD hδ hδ1 CA msgOf a_out).length : ℝ)
      ≤ 2 / (section18InnerThreshold' composition δ) ^ (2 ^ composition.outer.params.depth : ℕ) := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  exact (concreteR2RepeatedGame_targetIndexedReadout realization hcard tupleD hδ hδ1 a_out
    (concreteR2TCAGamePerAout realization hcard tupleD CA a_out (msgOf a_out))
    (concreteR2PathStrategyRepeatedFam realization hcard tupleD a_out (msgOf a_out)
      (concreteR2DefaultOuterPoint realization))
    (fun _ => (0 : (Fin composition.inner.source.extensionDegree → realization.L)
      →ₗ[realization.L] realization.L))).choose_spec.2.1

/-- The explained-index readout with the index bounded by the list length: under the hypotheses of
`concreteR2_explained_of_not_targetUnexplainedRep`, some
`j0 < (concreteR2AssignmentsRep … (left e.1)).length` has a node assignment that agrees at every
depth along the sampled leaf with the path prover `concreteR2PathStrategyRepeatedFam`. The proof
applies `exists_bounded_index_value_of_not_unexplained` with the list length as the bound; the
corresponding real length bound is `concreteR2AssignmentsRep_length_le_real`. -/
theorem concreteR2_explainedIndexRep_tight
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (hreads : Section18PathSlotReadsCommitmentPerAout realization hcard tupleD CA e
      (msgOf ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)))
    (hNot : ¬ concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf e) :
    let := realization.fieldL
    let := realization.fintypeL
    let := realization.decEqL
    let := concreteR2LinFintype realization
    ∃ j0 < (concreteR2AssignmentsRep realization hcard tupleD hδ hδ1 CA msgOf
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).length,
      ∀ h : Fin ((concreteR2RepeatedGame realization hcard tupleD
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth + 1),
        (concreteR2RepeatedGame realization hcard tupleD
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).assignmentAtOrDefault
            (concreteR2AssignmentsRep realization hcard tupleD hδ hδ1 CA msgOf
              ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
            (fun _ => (0 : (Fin composition.inner.source.extensionDegree → realization.L)
              →ₗ[realization.L] realization.L)) j0
            ((concreteR2RepeatedGame realization hcard tupleD
              ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
              (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) h) =
          concreteR2PathStrategyRepeatedFam realization hcard tupleD
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
            (msgOf ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
            (concreteR2DefaultOuterPoint realization)
            (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) h := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  have hExplained := concreteR2_explained_of_not_targetUnexplainedRep realization hcard tupleD
    hδ hδ1 CA msgOf e hreads hNot
  obtain ⟨j0, hj0range, hcons⟩ :=
    TreePathGame.exists_bounded_index_value_of_not_unexplained
      (G := concreteR2RepeatedGame realization hcard tupleD
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
      (P := concreteR2PathStrategyRepeatedFam realization hcard tupleD
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
        (msgOf ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
        (concreteR2DefaultOuterPoint realization))
      (assignments := concreteR2AssignmentsRep realization hcard tupleD hδ hδ1 CA msgOf
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
      (leaf := section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1)
      (fun _ => (0 : (Fin composition.inner.source.extensionDegree → realization.L)
        →ₗ[realization.L] realization.L)) (le_refl _) hExplained
  exact ⟨j0, List.mem_range.mp hj0range, hcons⟩

/-- The `j0`-th node assignment of the list `concreteR2AssignmentsRep … a_out` (the zero assignment
when `j0` is out of range), as an `OuterTreeNodeAssignment`. The node-assignment type
`Node → Range` of the repeated game coincides by definition with that of the `L^τ`-position
Hadamard game, so the σ-reconstruction `outerTree_reconstructProj` applies to it. -/
noncomputable def concreteR2NaRep
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (j0 : ℕ)
    (a_out : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) : by
      let := realization.fieldL
      let := concreteR2LinFintype realization
      exact OuterTreeNodeAssignment composition (ConcreteR2Geom realization hcard) tupleD
        realization.L (Fin composition.inner.source.extensionDegree → realization.L) a_out := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  exact (concreteR2RepeatedGame realization hcard tupleD a_out).assignmentAtOrDefault
    (concreteR2AssignmentsRep realization hcard tupleD hδ hδ1 CA msgOf a_out)
    (fun _ => (0 : (Fin composition.inner.source.extensionDegree → realization.L)
      →ₗ[realization.L] realization.L)) j0

/-- The outer assignment at `a` given by `outerTree_reconstructProj` from the node table
`concreteR2NaRep … j0 a` (transported by `concreteR2ValueEquiv`). The candidate at a label `ω` is
`concreteInnerMsgToOuterTarget (msgOf a (omegaToLeaf a ω))`, admitted when its values along the
path to that leaf agree with the node table. The assignment satisfies `a`
(`concreteR2Sigma0Rep_sat`), and its leaf projection at an admitted label is the candidate
(`concreteR2Sigma0Rep_leafProj_of_readout`). -/
noncomputable def concreteR2Sigma0Rep
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded) (j0 : ℕ)
    (a : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) :
    (composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).SigmaA.Decoded := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  exact
    (realization.outerTree_reconstructProj (ConcreteR2OuterTuple realization tupleD) a
      (fun ω f => f = realization.concreteInnerMsgToOuterTarget
            (msgOf a (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD) a ω))
          ∧ ∀ h : Fin composition.outer.params.depth,
              f.1 (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD) a
                    (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD) a ω) h)
                = (concreteR2ValueEquiv realization).symm
                    (concreteR2NaRep realization hcard tupleD hδ hδ1 CA msgOf j0 a
                      ((composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a).nodeAt
                        (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD) a ω)
                        ⟨h.1, by
                          rw [composition.outerTree.treeShape_depth_eq
                            (ConcreteR2OuterTuple realization tupleD) a]
                          exact Nat.lt_succ_of_lt h.2⟩)))
      (fun node => (concreteR2ValueEquiv realization).symm
        (concreteR2NaRep realization hcard tupleD hδ hδ1 CA msgOf j0 a node))
      (fun _ω _f _g hf hg => hf.1.trans hg.1.symm)
      (fun _ω _f hsel h => hsel.2 h)).choose

/-- The reconstructed σ `concreteR2Sigma0Rep` satisfies its outer vertex `a` (Prop 18.4(a)). -/
theorem concreteR2Sigma0Rep_sat
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded) (j0 : ℕ)
    (a : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) :
    (composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.sat a
      (concreteR2Sigma0Rep realization hcard tupleD hδ hδ1 CA msgOf j0 a) := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  rw [composition.outerTree.sat_treeSat_iff]
  exact treeConsistent_of_nodeVal
    (fun node => (concreteR2ValueEquiv realization).symm
      (concreteR2NaRep realization hcard tupleD hδ hδ1 CA msgOf j0 a node))
    (realization.outerTree_reconstructProj (ConcreteR2OuterTuple realization tupleD) a
      (fun ω f => f = realization.concreteInnerMsgToOuterTarget
            (msgOf a
              (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD) a ω))
          ∧ ∀ h : Fin composition.outer.params.depth,
              f.1 (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD) a
                    (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD) a ω) h)
                = (concreteR2ValueEquiv realization).symm
                    (concreteR2NaRep realization hcard tupleD hδ hδ1 CA msgOf j0 a
                      ((composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a).nodeAt
                        (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD) a ω)
                        ⟨h.1, by
                          rw [composition.outerTree.treeShape_depth_eq
                            (ConcreteR2OuterTuple realization tupleD) a]
                          exact Nat.lt_succ_of_lt h.2⟩)))
      (fun node => (concreteR2ValueEquiv realization).symm
        (concreteR2NaRep realization hcard tupleD hδ hδ1 CA msgOf j0 a node))
      (fun _ω _f _g hf hg => hf.1.trans hg.1.symm)
      (fun _ω _f hsel h => hsel.2 h)).choose_spec.1

/-- The leaf projection (Definition 7.5(3)) at the label `ξ` of the reconstructed assignment
`concreteR2Sigma0Rep … msgOf j0 a`: one outer-target message for each outer left vertex and
label. -/
noncomputable def concreteR2GFamRep
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded) (j0 : ℕ)
    (a : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (ξ : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.Omega) :
    composition.outer.targetDomain.Decoded :=
  composition.outerTree.leafProj (ConcreteR2OuterTuple realization tupleD) a
    (concreteR2Sigma0Rep realization hcard tupleD hδ hδ1 CA msgOf j0 a) ξ

/-- Reconstructing an assignment from the leaf projections `concreteR2GFamRep` (by
`leafProjReconstruct`) gives back the values of `σ₀ = concreteR2Sigma0Rep` at every depth along
each reader leaf `omegaToLeaf (readerOmega ω)`. -/
theorem concreteR2GFamRep_leafEvalOf_image
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded) (j0 : ℕ)
    (a : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (ω : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.Omega)
    (h : Fin (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a).depth) :
    composition.outerTree.leafEvalOf (ConcreteR2OuterTuple realization tupleD) a
        (leafProjReconstruct (input := composition) (geom := ConcreteR2Geom realization hcard)
          (tupleD := tupleD) composition.outerTree_leafProjSurj a
          (concreteR2GFamRep realization hcard tupleD hδ hδ1 CA msgOf j0 a))
        (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD) a
          (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD) ω)) h =
      composition.outerTree.leafEvalOf (ConcreteR2OuterTuple realization tupleD) a
        (concreteR2Sigma0Rep realization hcard tupleD hδ hδ1 CA msgOf j0 a)
        (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD) a
          (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD) ω)) h := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  set σ₀ := concreteR2Sigma0Rep realization hcard tupleD hδ hδ1 CA msgOf j0 a with hσ₀
  have hdepth := composition.outerTree.treeShape_depth_eq (ConcreteR2OuterTuple realization tupleD) a
  have hlt : h.1 < composition.outer.params.depth := by rw [← hdepth]; exact h.2
  set h' : Fin composition.outer.params.depth := ⟨h.1, hlt⟩ with hh'
  have hidx : (⟨h'.1, by rw [composition.outerTree.treeShape_depth_eq]; exact h'.2⟩ :
      Fin (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a).depth) = h :=
    Fin.ext rfl
  rw [← hidx,
    leafProjReconstruct_leafEvalOf (input := composition)
      (geom := ConcreteR2Geom realization hcard) (tupleD := tupleD)
      composition.outerTree_graphLabelEval composition.outerTree_leafProjSurj a
      (concreteR2GFamRep realization hcard tupleD hδ hδ1 CA msgOf j0 a) ω h',
    ← composition.outerTree_graphLabelEval (ConcreteR2OuterTuple realization tupleD) a σ₀ ω h',
    composition.outerTree.proj_eq_leaf]
  rfl

/-- The assignment `leafProjReconstruct` builds from the leaf projections
`concreteR2GFamRep … a` satisfies the outer vertex `a` (Proposition 18.4(a)). It is the
hypothesis `hsat` of `sigma_outerTargetSatWithUnexplained_ofLeafProj`. -/
theorem concreteR2GFamRep_hsat
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded) (j0 : ℕ)
    (a : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) :
    (composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.sat a
      (leafProjReconstruct (input := composition) (geom := ConcreteR2Geom realization hcard)
        (tupleD := tupleD) composition.outerTree_leafProjSurj a
        (concreteR2GFamRep realization hcard tupleD hδ hδ1 CA msgOf j0 a)) := by
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  have hσ0sat := concreteR2Sigma0Rep_sat realization hcard tupleD hδ hδ1 CA msgOf j0 a
  rw [composition.outerTree.sat_treeSat_iff] at hσ0sat ⊢
  obtain ⟨nodeVal, hnode⟩ := hσ0sat
  refine treeConsistent_of_nodeVal nodeVal (fun ξ h => ?_)
  obtain ⟨ω, rfl⟩ :=
    composition.outerTree_omegaToLeafSurj (ConcreteR2OuterTuple realization tupleD) a ξ
  rw [concreteR2GFamRep_leafEvalOf_image realization hcard tupleD hδ hδ1 CA msgOf j0 a ω h]
  exact hnode _ h


/-- At a prefix depth `h < depth`, the path prover
`concreteR2PathStrategyRepeatedFam … msgOf defaultPoint` answers, at `leaf`, the path functional
`concreteR2PathAnswerOfInnerDecoded (msgOf leaf)` at the path point `pointSpec … leaf h`. The
analogue for the Hadamard game `concreteR2HadamardGame` is
`concreteR2PathStrategyGameOfInnerDecodedFam_prefix_value`. -/
theorem concreteR2PathStrategyRepeatedFam_prefix_value
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (a_out : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (msgOf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point)
    (leaf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf)
    (h : Fin composition.outer.params.depth) :
    let := realization.fieldF
    let := realization.fieldL
    let := realization.fintypeF
    let := realization.fintypeL
    let := realization.decEqF
    let := realization.decEqL
    concreteR2PathStrategyRepeatedFam realization hcard tupleD a_out msgOf defaultPoint leaf
        ⟨h.1, by
          change h.1 < (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
            a_out).depth + 1
          rw [composition.outerTree.treeShape_depth_eq (ConcreteR2OuterTuple realization tupleD) a_out]
          exact Nat.lt_succ_of_lt h.2⟩
      = concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf)
          (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD) a_out leaf h) := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  show (by
      let := realization.fieldF
      let := realization.fieldL
      let := realization.fintypeF
      let := realization.fintypeL
      let := realization.decEqF
      let := realization.decEqL
      by_cases hh : h.1 < composition.outer.params.depth
      · exact concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf)
          (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD) a_out leaf
            ⟨h.1, hh⟩)
      · exact concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf) defaultPoint)
    = concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf)
        (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD) a_out leaf h)
  rw [dite_eq_left h.2]

/-- **Explained-index readout for the repeated game** (proof of Proposition 18.4). Suppose the
path-slot reads property `hreads` holds on the edge `e` and `e` lies outside the bad event
`concreteR2TargetUnexplainedRep` (`hNot`). Then there is an index
`jw < section18TargetOuterListLen composition δ` such that, at every depth `h` along the sampled
leaf, the node table `concreteR2NaRep … jw (left e)` equals the path functional
`concreteR2PathAnswerOfInnerDecoded (msgOf (left e) (sampled leaf))` at the path point. The proof
combines `concreteR2_explainedIndexRep` with `concreteR2PathStrategyRepeatedFam_prefix_value`. -/
theorem concreteR2NaRep_pathConsistent_explainedIndexRep
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (hreads : Section18PathSlotReadsCommitmentPerAout realization hcard tupleD CA e
      (msgOf ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)))
    (hNot : ¬ concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf e) :
    ∃ jw ∈ List.range (section18TargetOuterListLen composition δ),
      ∀ h : Fin composition.outer.params.depth,
        concreteR2NaRep realization hcard tupleD hδ hδ1 CA msgOf jw
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
            ((composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
              (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                  ((composition.outer.instanceOf
                    (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)))
              ⟨h.1, by
                rw [composition.outerTree.treeShape_depth_eq
                  (ConcreteR2OuterTuple realization tupleD)
                  ((composition.outer.instanceOf
                    (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)]
                exact Nat.lt_succ_of_lt h.2⟩)
          = concreteR2PathAnswerOfInnerDecoded realization
              (msgOf ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                  ((composition.outer.instanceOf
                    (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                  (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                    ((composition.outer.instanceOf
                      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1))))
              (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                  ((composition.outer.instanceOf
                    (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                  (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                    ((composition.outer.instanceOf
                      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)))
                h) := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let := concreteR2LinFintype realization
  classical
  obtain ⟨jw, hjw, hcons0⟩ :=
    concreteR2_explainedIndexRep realization hcard tupleD hδ hδ1 CA msgOf e hreads hNot
  refine ⟨jw, hjw, fun h => ?_⟩
  -- The readout at depth `h`, followed by the prefix value of the path prover.
  have key := hcons0 ⟨h.1, by
      change h.1 < (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth + 1
      rw [composition.outerTree.treeShape_depth_eq (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)]
      exact Nat.lt_succ_of_lt h.2⟩
  refine key.trans ?_
  exact concreteR2PathStrategyRepeatedFam_prefix_value realization hcard tupleD
    ((composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
    (msgOf ((composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
    (concreteR2DefaultOuterPoint realization)
    (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
      (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1))) h

/-- For `deltaMin ≤ δ < 1`, the §18 target list length `section18TargetOuterListLen composition δ`
is positive. Only the composition parameters enter (the same arithmetic as
`honest_targetOuterListLen_pos`). -/
theorem concreteR2_targetOuterListLen_pos
    {composition : Section18CompositionInput}
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1) :
    0 < section18TargetOuterListLen composition δ := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (section18ComposedQuality composition).deltaMin_pos hδ
  unfold section18TargetOuterListLen
  apply Nat.ceil_pos.mpr
  apply mul_pos
  · have hsq0 : 0 < δ ^ (2 : ℕ) := pow_pos hδ0 2
    have hsq1 : δ ^ (2 : ℕ) < 1 := by
      have : δ ^ (2 : ℕ) ≤ δ := by
        calc δ ^ (2 : ℕ) = δ * δ := by ring
          _ ≤ 1 * δ := by nlinarith [hδ0, hδ1]
          _ = δ := one_mul δ
      linarith
    have harg : 0 < (1 / δ) * composition.inner.quality.listMax.bound (δ ^ (2 : ℕ)) :=
      mul_pos (one_div_pos.mpr hδ0)
        (composition.inner.quality.listMax.positive _ hsq0 hsq1)
    exact_mod_cast Nat.ceil_pos.mpr harg
  · have hin'0 : 0 < section18InnerThreshold' composition δ :=
      section18InnerThreshold'_pos composition hδ0
    positivity

/-- **The §15 RM-Hadamard value duality** (used for the code item of Proposition 18.4). For a
decoded inner message `dflt` and an outer target point `p`, the value at `p` of the outer-target
message `concreteInnerMsgToOuterTarget dflt` corresponds under `concreteR2ValueEquiv` to the path
functional `concreteR2PathAnswerOfInnerDecoded dflt p`.

Both sides are read off the RM-Hadamard polynomial extracted from `dflt`
(`ConcreteInnerRMHad.extractRMHadPolynomialWithDegree`). The left side is its evaluation at `p`
(by `concreteInnerMsgToOuterTarget_eq_code` and
`ConcreteInnerRMHad.innerMsgToOuterTargetDecodedWithDegree_apply`), mapped to `L^τ` by `vecOf`;
the path functional is `piDualEquiv` of the same vector, and `concreteR2ValueEquiv` is built from
`(Pi.basisFun …).constr`, which equals `piDualEquiv`. -/
theorem concreteR2_pathAnswer_valueDuality
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (dflt : composition.inner.sourceDomain.Decoded)
    (p : composition.outer.targetDomain.Point) :
    let := realization.fieldF
    let := realization.fieldL
    let := realization.fintypeF
    let := realization.fintypeL
    let := realization.decEqF
    let := realization.decEqL
    let := concreteR2LinFintype realization
    (realization.concreteInnerMsgToOuterTarget dflt).1 p
      = (concreteR2ValueEquiv realization).symm
          (concreteR2PathAnswerOfInnerDecoded realization dflt p) := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let := concreteR2LinFintype realization
  -- (B) The §15 coordinate functional `basisFun.constr` is `piDualEquiv` (both send `w` to the
  -- linear form `u ↦ ∑ uᵢ wᵢ`).
  have hB : ∀ w : Fin composition.inner.source.extensionDegree → realization.L,
      ((Pi.basisFun realization.L (Fin composition.inner.source.extensionDegree)).constr realization.L) w
        = PCP.FiniteLinearAlgebra.piDualEquiv (Fin composition.inner.source.extensionDegree)
            realization.L w := by
    intro w
    apply LinearMap.ext
    intro u
    rw [Module.Basis.constr_apply_fintype,
      PCP.FiniteLinearAlgebra.piDualEquiv_apply_apply]
    simp
  -- (A) The §15 value transport reads the extracted RM-Hadamard polynomial of `dflt` at the
  -- transported point (`decodedEquivOfEq_apply` + `concreteInnerMsgToOuterTarget_eq_code` +
  -- `innerMsgToOuterTargetDecodedWithDegree_apply`).
  have hA : FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode
        ((realization.concreteInnerMsgToOuterTarget dflt).1 p)
      = MvPolynomial.eval
          (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode p)
          (ConcreteInnerRMHad.extractRMHadPolynomialWithDegree realization.vecOf
            (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code dflt)) := by
    have hmap := FunctionDomain.decodedEquivOfEq_apply realization.outerTargetDomain_eq_rmCode
      (realization.concreteInnerMsgToOuterTarget dflt)
      (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode p)
    rw [Equiv.symm_apply_apply] at hmap
    rw [← hmap, realization.concreteInnerMsgToOuterTarget_eq_code,
      reedMuller_to_rmCode_decodedEquiv_symm_apply]
    exact ConcreteInnerRMHad.innerMsgToOuterTargetDecodedWithDegree_apply _ _ _ _ _
  rw [Equiv.eq_symm_apply]
  -- Unfold both sides; then rewrite with (A) and (B).
  show ((Pi.basisFun realization.L (Fin composition.inner.source.extensionDegree)).constr realization.L)
        (realization.vecOf (FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode
          ((realization.concreteInnerMsgToOuterTarget dflt).1 p)))
      = PCP.FiniteLinearAlgebra.piDualEquiv (Fin composition.inner.source.extensionDegree)
          realization.L
          (realization.vecOf (MvPolynomial.eval
            (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode p)
            (ConcreteInnerRMHad.extractRMHadPolynomialWithDegree realization.vecOf
              (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code dflt))))
  rw [hA, hB]

/-- **Projection identity from a readout.** Let `jw` be an index such that the node table
`concreteR2NaRep … jw (left e)` agrees, at every depth along the sampled leaf, with the path
functional of `msgOf (left e) (sampled leaf)` (`hreadout`). Then the leaf projection
(Definition 7.5(3)) at the label of `e` of the reconstructed assignment
`concreteR2Sigma0Rep … msgOf jw (left e)` is `concreteInnerMsgToOuterTarget (msgOf (left e)
(sampled leaf))`. No bound on `jw` is assumed. Used by
`concreteR2Sigma0Rep_leafProj_eq_innerMsgToOuterTarget` and
`concreteR2GFamRepUnion_explainedBranch`. -/
theorem concreteR2Sigma0Rep_leafProj_of_readout
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ1 : δ < 1)
    (hδ : (section18ComposedQuality composition).deltaMin ≤ δ)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (jw : ℕ)
    (hreadout :
          ∀ h : Fin composition.outer.params.depth,
            concreteR2NaRep realization hcard tupleD hδ hδ1 CA msgOf jw
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                ((composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
                    ((composition.outer.instanceOf
                      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
                  (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                    ((composition.outer.instanceOf
                      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                    (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                      ((composition.outer.instanceOf
                        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)))
                  ⟨h.1, by
                    rw [composition.outerTree.treeShape_depth_eq
                      (ConcreteR2OuterTuple realization tupleD)
                      ((composition.outer.instanceOf
                        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)]
                    exact Nat.lt_succ_of_lt h.2⟩)
              = concreteR2PathAnswerOfInnerDecoded realization
                  (msgOf ((composition.outer.instanceOf
                      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                    (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                      ((composition.outer.instanceOf
                        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                      (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                        ((composition.outer.instanceOf
                          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1))))
                  (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD)
                    ((composition.outer.instanceOf
                      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                    (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                      ((composition.outer.instanceOf
                        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                      (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                        ((composition.outer.instanceOf
                          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)))
                h)) :
      composition.outerTree.leafProj (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          (concreteR2Sigma0Rep realization hcard tupleD hδ hδ1 CA msgOf jw
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)
        = realization.concreteInnerMsgToOuterTarget
            (msgOf ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
              (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                  ((composition.outer.instanceOf
                    (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)))) := by
  classical
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let := concreteR2LinFintype realization
  exact
    (realization.outerTree_reconstructProj (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
        (fun ω f => f = realization.concreteInnerMsgToOuterTarget
              (msgOf ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                  ((composition.outer.instanceOf
                    (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1) ω))
            ∧ ∀ h : Fin composition.outer.params.depth,
                f.1 (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD)
                      ((composition.outer.instanceOf
                        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                      (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                        ((composition.outer.instanceOf
                          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1) ω) h)
                  = (concreteR2ValueEquiv realization).symm
                      (concreteR2NaRep realization hcard tupleD hδ hδ1 CA msgOf jw
                        ((composition.outer.instanceOf
                          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                        ((composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
                            ((composition.outer.instanceOf
                              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
                          (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                            ((composition.outer.instanceOf
                              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1) ω)
                          ⟨h.1, by
                            rw [composition.outerTree.treeShape_depth_eq
                              (ConcreteR2OuterTuple realization tupleD)
                              ((composition.outer.instanceOf
                                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)]
                            exact Nat.lt_succ_of_lt h.2⟩)))
        (fun node => (concreteR2ValueEquiv realization).symm
          (concreteR2NaRep realization hcard tupleD hδ hδ1 CA msgOf jw
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1) node))
        (fun _ω _f _g hf hg => hf.1.trans hg.1.symm)
        (fun _ω _f hsel h => hsel.2 h)).choose_spec.2
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)
        (realization.concreteInnerMsgToOuterTarget
          (msgOf ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
            (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
              ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
              (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)))))
        ⟨rfl, fun h =>
          (concreteR2_pathAnswer_valueDuality realization
              (msgOf ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                  ((composition.outer.instanceOf
                    (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                  (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                    ((composition.outer.instanceOf
                      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1))))
              (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                  ((composition.outer.instanceOf
                    (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                  (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                    ((composition.outer.instanceOf
                      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1))) h)).trans
            (congrArg (concreteR2ValueEquiv realization).symm (hreadout h).symm)⟩

/-- **The projection identity for the repeated game** (proof of Proposition 18.4). If the path-slot
reads property `hreads` holds on the edge `e` and `e` lies outside the bad event
`concreteR2TargetUnexplainedRep` (`hNot`), then for some `j0 < section18TargetOuterListLen
composition δ` the leaf projection at the label of `e` of `concreteR2Sigma0Rep … msgOf j0 (left e)`
equals `concreteInnerMsgToOuterTarget (msgOf (left e) (sampled leaf))`. The index comes from
`concreteR2NaRep_pathConsistent_explainedIndexRep` and the identity from
`concreteR2Sigma0Rep_leafProj_of_readout`. -/
theorem concreteR2Sigma0Rep_leafProj_eq_innerMsgToOuterTarget
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    {δ : ℝ} (hδ1 : δ < 1)
    (hδ : (section18ComposedQuality composition).deltaMin ≤ δ)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (hreads : Section18PathSlotReadsCommitmentPerAout realization hcard tupleD CA e
      (msgOf ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)))
    (hNot : ¬ concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgOf e) :
    ∃ j0 ∈ List.range (section18TargetOuterListLen composition δ),
      composition.outerTree.leafProj (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          (concreteR2Sigma0Rep realization hcard tupleD hδ hδ1 CA msgOf j0
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)
        = realization.concreteInnerMsgToOuterTarget
            (msgOf ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
              (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                  ((composition.outer.instanceOf
                    (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)))) := by
  classical
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let := concreteR2LinFintype realization
  obtain ⟨jw, hjw, hreadout⟩ :=
    concreteR2NaRep_pathConsistent_explainedIndexRep realization hcard tupleD hδ hδ1 CA msgOf e
      hreads hNot
  exact ⟨jw, hjw,
    concreteR2Sigma0Rep_leafProj_of_readout realization hcard tupleD hδ1 hδ CA msgOf e jw hreadout⟩


/-- **Prefix path consistency** (the satisfaction step in the proof of Proposition 18.4, item 1).
Let `σ` satisfy the outer vertex `a_out`, and suppose its leaf projection at the label `ξ` is
`concreteInnerMsgToOuterTarget (msgOf ξ_out)`, where `ξ_out = omegaToLeaf (readerOmega ξ)` is the
reader leaf of `ξ` (`hproj`). Then at every depth `h < depth`, the value at the depth-`h` node on
the path to `ξ_out` of the node table that `sat_treeSat_iff` gives for `σ`, transported by
`concreteR2ValueEquiv`, equals the path functional `concreteR2PathAnswerOfInnerDecoded (msgOf ξ_out)`
at the path point `pointSpec … ξ_out h`. Used by `concreteR2_accepts_of_sat_leafProj`.

Proof: the node value is a leaf evaluation of `σ` (`TreeConsistent.nodeVal_spec`), which is the
value of `leafProj σ ξ` at the path point by `outerTree_graphLabelEval` and `proj_eq_leaf`;
`hproj` and the value duality `concreteR2_pathAnswer_valueDuality` finish. -/
theorem concreteR2_nodeVal_pathConsistent_prefix
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (σ : (composition.outer.instanceOf tuple).SigmaA.Decoded)
    (hsat : (composition.outer.instanceOf tuple).evalGraph.graph.sat a_out σ)
    (msgOf : (composition.outerTree.treeShape tuple a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (ξ : (composition.outer.instanceOf tuple).evalGraph.graph.Omega)
    (hproj : composition.outerTree.leafProj tuple a_out σ ξ
        = realization.concreteInnerMsgToOuterTarget
            (msgOf (composition.outerTree.omegaToLeaf tuple a_out
              (composition.outerTree.readerOmega tuple ξ))))
    (h : Fin composition.outer.params.depth) :
    let := realization.fieldF
    let := realization.fieldL
    let := realization.fintypeF
    let := realization.fintypeL
    let := realization.decEqF
    let := realization.decEqL
    let := concreteR2LinFintype realization
    concreteR2ValueEquiv realization
        (((composition.outerTree.sat_treeSat_iff tuple a_out σ).mp hsat).nodeVal
          ((composition.outerTree.treeShape tuple a_out).nodeAt
            (composition.outerTree.omegaToLeaf tuple a_out
              (composition.outerTree.readerOmega tuple ξ))
            ⟨h.1, by
              rw [composition.outerTree.treeShape_depth_eq tuple a_out]
              exact Nat.lt_succ_of_lt h.2⟩))
      = concreteR2PathAnswerOfInnerDecoded realization
          (msgOf (composition.outerTree.omegaToLeaf tuple a_out
            (composition.outerTree.readerOmega tuple ξ)))
          (composition.outerTree.pointSpec tuple a_out
            (composition.outerTree.omegaToLeaf tuple a_out
              (composition.outerTree.readerOmega tuple ξ)) h) := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let := concreteR2LinFintype realization
  have hgle := composition.outerTree_graphLabelEval tuple a_out σ ξ h
  rw [composition.outerTree.proj_eq_leaf, hproj] at hgle
  have hspec := (((composition.outerTree.sat_treeSat_iff tuple a_out σ).mp hsat).nodeVal_spec
    (composition.outerTree.omegaToLeaf tuple a_out (composition.outerTree.readerOmega tuple ξ))
    ⟨h.1, by rw [composition.outerTree.treeShape_depth_eq tuple a_out]; exact h.2⟩)
  calc concreteR2ValueEquiv realization
          (((composition.outerTree.sat_treeSat_iff tuple a_out σ).mp hsat).nodeVal
            ((composition.outerTree.treeShape tuple a_out).nodeAt
              (composition.outerTree.omegaToLeaf tuple a_out
                (composition.outerTree.readerOmega tuple ξ))
              ⟨h.1, by
                rw [composition.outerTree.treeShape_depth_eq tuple a_out]
                exact Nat.lt_succ_of_lt h.2⟩))
      = concreteR2ValueEquiv realization
          ((realization.concreteInnerMsgToOuterTarget
            (msgOf (composition.outerTree.omegaToLeaf tuple a_out
              (composition.outerTree.readerOmega tuple ξ)))).1
            (composition.outerTree.pointSpec tuple a_out
              (composition.outerTree.omegaToLeaf tuple a_out
                (composition.outerTree.readerOmega tuple ξ)) h)) := by
        congr 1
        exact (hgle.trans hspec).symm
    _ = concreteR2PathAnswerOfInnerDecoded realization
          (msgOf (composition.outerTree.omegaToLeaf tuple a_out
            (composition.outerTree.readerOmega tuple ξ)))
          (composition.outerTree.pointSpec tuple a_out
            (composition.outerTree.omegaToLeaf tuple a_out
              (composition.outerTree.readerOmega tuple ξ)) h) := by
        rw [concreteR2_pathAnswer_valueDuality]
        exact Equiv.apply_symm_apply _ _

/-- **Leaf recovery at the leaf row** (`RegularTreeShape`): the canonical leaf through the
depth-`depth` node on the path to a leaf is that leaf, since at the leaf row a node's prefix is the
whole leaf. Used for the leaf-row case of `concreteR2_accepts_of_sat_leafProj` and
`concreteR2_pathSlotReadsCommitmentPerAout`. -/
theorem nodeCanonicalLeaf_nodeAt_depth {S : RegularTreeShape} (leaf : S.Leaf) :
    S.nodeCanonicalLeaf (S.nodeAt leaf ⟨S.depth, Nat.lt_succ_self _⟩) = leaf := by
  funext j
  unfold RegularTreeShape.nodeCanonicalLeaf
  rw [dite_eq_left (show j.1 < (S.nodeAt leaf ⟨S.depth, Nat.lt_succ_self _⟩).1.1 from j.2)]
  rfl

/-- At a prefix depth `h < depth`, the path prover
`concreteR2PathStrategyGameOfInnerDecodedFam … msgOf defaultPoint` of the Hadamard game answers,
at `leaf`, the path functional `concreteR2PathAnswerOfInnerDecoded (msgOf leaf)` at the path point
`pointSpec … leaf h`. This is `concreteR2PathStrategyOfInnerDecodedFam_prefix_apply` as an
equality of linear maps. -/
theorem concreteR2PathStrategyGameOfInnerDecodedFam_prefix_value
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (msgOf : (composition.outerTree.treeShape tuple a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point)
    (leaf : (composition.outerTree.treeShape tuple a_out).Leaf)
    (h : Fin composition.outer.params.depth) :
    let := realization.fieldF
    let := realization.fieldL
    let := realization.fintypeF
    let := realization.fintypeL
    let := realization.decEqF
    let := realization.decEqL
    concreteR2PathStrategyGameOfInnerDecodedFam realization tuple a_out msgOf defaultPoint leaf
        ⟨h.1, by
          change h.1 < (composition.outerTree.treeShape tuple a_out).depth + 1
          rw [composition.outerTree.treeShape_depth_eq tuple a_out]
          exact Nat.lt_succ_of_lt h.2⟩
      = concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf)
          (composition.outerTree.pointSpec tuple a_out leaf h) := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  apply LinearMap.ext
  intro y
  rw [concreteR2PathAnswerOfInnerDecoded_apply]
  exact concreteR2PathStrategyOfInnerDecodedFam_prefix_apply realization tuple a_out msgOf
    defaultPoint leaf h y

/-- At the leaf-row index (depth `depth`), the path prover
`concreteR2PathStrategyGameOfInnerDecodedFam … msgOf defaultPoint` answers, at `leaf`, the path
functional of `msgOf leaf` at `defaultPoint` (the `else` branch of
`concreteR2PathStrategyOfInnerDecodedFam`). -/
theorem concreteR2PathStrategyGameOfInnerDecodedFam_last_value
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (msgOf : (composition.outerTree.treeShape tuple a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point)
    (leaf : (composition.outerTree.treeShape tuple a_out).Leaf) :
    let := realization.fieldF
    let := realization.fieldL
    let := realization.fintypeF
    let := realization.fintypeL
    let := realization.decEqF
    let := realization.decEqL
    concreteR2PathStrategyGameOfInnerDecodedFam realization tuple a_out msgOf defaultPoint leaf
        ⟨(composition.outerTree.treeShape tuple a_out).depth, Nat.lt_succ_self _⟩
      = concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf) defaultPoint := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  show concreteR2PathStrategyOfInnerDecodedFam realization tuple a_out msgOf defaultPoint leaf
      ⟨(composition.outerTree.treeShape tuple a_out).depth, Nat.lt_succ_self _⟩
    = concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf) defaultPoint
  unfold concreteR2PathStrategyOfInnerDecodedFam
  exact dite_eq_right (show ¬ (composition.outerTree.treeShape tuple a_out).depth <
        composition.outer.params.depth by
      rw [composition.outerTree.treeShape_depth_eq tuple a_out]
      exact lt_irrefl _)

/--
The tree prover of the Hadamard game `concreteR2HadamardGame … a_out` built from an outer
assignment `σ` that satisfies `a_out` (Proposition 18.4, item 1). Its node table is:
* on a prefix node (`node.1.1 < depth`), the value of the node table that `sat_treeSat_iff` gives
  for `σ`, transported by `concreteR2ValueEquiv`;
* on a leaf-row node, the path functional of `msgOf (nodeCanonicalLeaf node)` at the default outer
  point (the paper's default convention for the last answer).

It depends on `(a_out, σ, msgOf)` only, not on a sampled label or leaf, as the §17 readout
(Proposition 17.2) requires of a tree prover. `concreteR2_accept_of_innerSat_fam` shows that it is
accepted on edges at `a_out` whose leaf projection matches `msgOf`. -/
noncomputable def concreteR2TCA
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (σ : (composition.outer.instanceOf tuple).SigmaA.Decoded)
    (hsat : (composition.outer.instanceOf tuple).evalGraph.graph.sat a_out σ)
    (msgOf : (composition.outerTree.treeShape tuple a_out).Leaf →
      composition.inner.sourceDomain.Decoded) :
    (concreteR2HadamardGame realization tuple a_out).TreeStrategy :=
  concreteR2TSat realization tuple a_out
    (fun node =>
      if node.1.1 < (composition.outerTree.treeShape tuple a_out).depth then
        concreteR2ValueEquiv realization
          (((composition.outerTree.sat_treeSat_iff tuple a_out σ).mp hsat).nodeVal node)
      else
        concreteR2PathAnswerOfInnerDecoded realization
          (msgOf ((composition.outerTree.treeShape tuple a_out).nodeCanonicalLeaf node))
          (concreteR2DefaultOuterPoint realization))

/-- **Acceptance at a satisfied vertex** (Proposition 18.4, item 1). Let `σ` satisfy `a_out`, with
leaf projection at `ξ` equal to `concreteInnerMsgToOuterTarget (msgOf ξ_out)`, where
`ξ_out = omegaToLeaf (readerOmega ξ)`. Then at every position `x` and the leaf `ξ_out`, the game
`concreteR2HadamardGame … a_out` accepts the tree prover with the node table of `concreteR2TCA`
against the path prover `concreteR2PathStrategyGameOfInnerDecodedFam … msgOf`. Prefix depths follow
from `concreteR2_nodeVal_pathConsistent_prefix`, the leaf row from
`nodeCanonicalLeaf_nodeAt_depth`. -/
theorem concreteR2_accepts_of_sat_leafProj
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (σ : (composition.outer.instanceOf tuple).SigmaA.Decoded)
    (hsat : (composition.outer.instanceOf tuple).evalGraph.graph.sat a_out σ)
    (msgOf : (composition.outerTree.treeShape tuple a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (ξ : (composition.outer.instanceOf tuple).evalGraph.graph.Omega)
    (hproj : composition.outerTree.leafProj tuple a_out σ ξ
        = realization.concreteInnerMsgToOuterTarget
            (msgOf (composition.outerTree.omegaToLeaf tuple a_out
              (composition.outerTree.readerOmega tuple ξ))))
    (x : (concreteR2HadamardGame realization tuple a_out).Position) :
    let := realization.fieldF
    let := realization.fieldL
    let := realization.fintypeF
    let := realization.fintypeL
    let := realization.decEqF
    let := realization.decEqL
    let := concreteR2LinFintype realization
    (concreteR2HadamardGame realization tuple a_out).accepts
      (concreteR2TSat realization tuple a_out
        (fun node =>
          if node.1.1 < (composition.outerTree.treeShape tuple a_out).depth then
            concreteR2ValueEquiv realization
              (((composition.outerTree.sat_treeSat_iff tuple a_out σ).mp hsat).nodeVal node)
          else
            concreteR2PathAnswerOfInnerDecoded realization
              (msgOf ((composition.outerTree.treeShape tuple a_out).nodeCanonicalLeaf node))
              (concreteR2DefaultOuterPoint realization)))
      (concreteR2PathStrategyGameOfInnerDecodedFam realization tuple a_out msgOf
        (concreteR2DefaultOuterPoint realization))
      x (composition.outerTree.omegaToLeaf tuple a_out (composition.outerTree.readerOmega tuple ξ)) := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let := concreteR2LinFintype realization
  apply concreteR2TSat_accepts_of_pathConsistent
  intro h
  set leaf₀ := composition.outerTree.omegaToLeaf tuple a_out
    (composition.outerTree.readerOmega tuple ξ) with hleaf₀
  by_cases hsplit : ((concreteR2HadamardGame realization tuple a_out).nodeAt leaf₀ h).1.1 <
      (composition.outerTree.treeShape tuple a_out).depth
  · -- Prefix depth: `concreteR2_nodeVal_pathConsistent_prefix` and the prefix value.
    refine (ite_eq_left hsplit).trans ?_
    have hlt' : h.1 < composition.outer.params.depth := by
      have : h.1 < (composition.outerTree.treeShape tuple a_out).depth := hsplit
      rwa [composition.outerTree.treeShape_depth_eq tuple a_out] at this
    exact (concreteR2_nodeVal_pathConsistent_prefix realization tuple a_out σ hsat msgOf ξ hproj
        ⟨h.1, hlt'⟩).trans
      (concreteR2PathStrategyGameOfInnerDecodedFam_prefix_value realization tuple a_out msgOf
        (concreteR2DefaultOuterPoint realization) leaf₀ ⟨h.1, hlt'⟩).symm
  · -- Leaf row: the node recovers its leaf, and the path prover answers at the default point.
    refine (ite_eq_right hsplit).trans ?_
    have heq : h.1 = (composition.outerTree.treeShape tuple a_out).depth :=
      le_antisymm (Nat.lt_succ_iff.mp h.2)
        (Nat.le_of_not_lt (fun hlt => hsplit hlt))
    have hh : h = ⟨(composition.outerTree.treeShape tuple a_out).depth, Nat.lt_succ_self _⟩ :=
      Fin.ext heq
    have hcl : (composition.outerTree.treeShape tuple a_out).nodeCanonicalLeaf
        ((concreteR2HadamardGame realization tuple a_out).nodeAt leaf₀ h) = leaf₀ := by
      rw [hh]; exact nodeCanonicalLeaf_nodeAt_depth leaf₀
    rw [hcl, hh]
    exact (concreteR2PathStrategyGameOfInnerDecodedFam_last_value realization tuple a_out msgOf
      (concreteR2DefaultOuterPoint realization) leaf₀).symm

/-- A graph label `ω` of the outer graph whose reader leaf `omegaToLeaf a_out (readerOmega ω)` is
the given leaf of the tree at `a_out`, chosen using the surjectivity field
`composition.outerTree_omegaToLeafSurj`. It lets `concreteR2ProjListMsgOf` turn a family indexed
by reader labels into one indexed by leaves. -/
noncomputable def concreteR2LeafToGraphOmega
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    {hcard : Fintype.card composition.inner.sourceDomain.Point = composition.inner.tupleCount}
    (tupleD : ConcreteR2TupleD realization hcard)
    (a_out : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (leaf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf) :
    (composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.Omega :=
  (composition.outerTree_omegaToLeafSurj (ConcreteR2OuterTuple realization tupleD) a_out leaf).choose

/-- The chosen graph label maps back to the leaf via `omegaToLeaf ∘ readerOmega`. -/
theorem concreteR2LeafToGraphOmega_spec
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    {hcard : Fintype.card composition.inner.sourceDomain.Point = composition.inner.tupleCount}
    (tupleD : ConcreteR2TupleD realization hcard)
    (a_out : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (leaf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf) :
    composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD) a_out
        (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
          (concreteR2LeafToGraphOmega realization tupleD a_out leaf)) = leaf :=
  (composition.outerTree_omegaToLeafSurj (ConcreteR2OuterTuple realization tupleD) a_out leaf).choose_spec

/-- The `i0`-th inner list-decoded message `section18InnerMsgAt … (right e) i0` (default `dflt`) at
the right vertex of the sampled outer edge `e` (the read `fin` in the proof of Proposition 18.4).
As in the paper, the right vertex is read from the edge, not computed from `(left e, label e)`:
after the right-degree reduction of §13 a label can belong to several right vertices, so there is
no function `(a, label) → right` (Definition 7.5). -/
noncomputable def concreteR2RightMsgOf
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CB : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).B →
      composition.inner.uniformStructure.SigmaB.Decoded)
    (dflt : composition.inner.sourceDomain.Decoded)
    {δin : ℝ} (i0 : ℕ)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD) :
    composition.inner.sourceDomain.Decoded :=
  section18InnerMsgAt composition (ConcreteR2Geom realization hcard) tupleD
    dflt CB (δ := δin)
    ((composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.right e.1) i0

/-- The `i0`-indexed right-message family at the sampled edge `e` is
`section18InnerMsgAt … dflt CB (right e) i0`, by definition. -/
theorem concreteR2RightMsgOf_queriedLeaf
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CB : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).B →
      composition.inner.uniformStructure.SigmaB.Decoded)
    (dflt : composition.inner.sourceDomain.Decoded)
    {δin : ℝ} (i0 : ℕ)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD) :
    concreteR2RightMsgOf realization hcard tupleD CB dflt (δin := δin) i0 e
      = section18InnerMsgAt composition (ConcreteR2Geom realization hcard) tupleD
          dflt CB (δ := δin)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.right e.1) i0 :=
  rfl

/-- **The `j0`-th projection candidate at a leaf** (the candidate
`σ_{a_out,j0}(ξ_out) = f_{a_out,ξ_out,j0}` of Proposition 18.4). For a left vertex `a_out` and a
leaf, it recovers a graph label of the leaf (`concreteR2LeafToGraphOmega`) and returns the `j0`-th
element (default `dflt`) of the per-leaf candidate list `section18ProjListPerLeaf` at that label's
reader label. Since the list depends only on `(a_out, readerOmega label)`, at the sampled leaf of
an edge `e` this is `(section18ProjList … e.1).getD j0 dflt`
(`concreteR2ProjListMsgOf_queriedLeaf`). The family is indexed by the position `j0` in the list,
not by the read message `fin`, because the reconstruction is fixed before the read is known. -/
noncomputable def concreteR2ProjListMsgOf
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (dflt : composition.inner.sourceDomain.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (j0 : ℕ)
    (a_out : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (leaf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf) :
    composition.inner.sourceDomain.Decoded :=
  (section18ProjListPerLeaf composition (ConcreteR2Geom realization hcard) tupleD CA hδ hδ1
    a_out
    ((ConcreteR2Geom realization hcard).readerOmega (ConcreteR2OuterTuple realization tupleD)
      (concreteR2LeafToGraphOmega realization tupleD a_out leaf))).getD j0 dflt

/-- On the sampled leaf of an edge `e`, the `j0`-th projection candidate
`concreteR2ProjListMsgOf … j0` is `(section18ProjList … e.1).getD j0 dflt` (the list of
Proposition 18.2, used in the proof of Proposition 18.4). Proof: the recovered label `ω'` has the
same reader leaf as `label e`, so `readerOmega ω' = readerOmega (label e)` by injectivity of
`omegaToLeaf`, and `section18ProjList … e.1` is by definition the per-leaf list at
`(left e, readerOmega (label e))`. -/
theorem concreteR2ProjListMsgOf_queriedLeaf
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (dflt : composition.inner.sourceDomain.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (j0 : ℕ)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD) :
    concreteR2ProjListMsgOf realization hcard tupleD CA dflt hδ hδ1 j0
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
        (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)))
      = (section18ProjList composition (ConcreteR2Geom realization hcard) tupleD CA
          hδ hδ1 e.1).getD j0 dflt := by
  classical
  set a_out := (composition.outer.instanceOf
    (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1 with ha
  set L₀ := composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD) a_out
    (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)) with hL₀
  have hspec := concreteR2LeafToGraphOmega_spec realization tupleD a_out L₀
  have hleafEq :
      composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD) a_out
          (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
            (concreteR2LeafToGraphOmega realization tupleD a_out L₀))
        = composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD) a_out
          (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)) := by
    rw [hspec]
  have hreaderEq :
      composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
          (concreteR2LeafToGraphOmega realization tupleD a_out L₀)
        = composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1) :=
    composition.outerTree.omegaToLeaf_injective (ConcreteR2OuterTuple realization tupleD) a_out hleafEq
  -- `section18ProjList … e.1` is the per-leaf list at `(left e.1, readerOmega (label e.1))`.
  show ((section18ProjListPerLeaf composition (ConcreteR2Geom realization hcard) tupleD CA hδ hδ1
      a_out
      (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
        (concreteR2LeafToGraphOmega realization tupleD a_out L₀))).getD j0 dflt) = _
  rw [hreaderEq]
  rfl

/-- **The leaf-projection family indexed by one target index.** With
`L = section18ProjLenBoundGlobal composition δ`, the index `j0` encodes the candidate index `j0 % L`,
which selects the candidate family `concreteR2ProjListMsgOf … (j0 % L)`, and the readout index
`j0 / L` into the node-assignment list (`concreteR2NaRep`); the value is `concreteR2GFamRep` at
these. It is the family `gFam` passed to `sigma_outerTargetSatWithUnexplained_ofLeafProj`, so
that one index covers both indices of Proposition 18.4(b). -/
noncomputable def concreteR2GFamRepUnion
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (dflt : composition.inner.sourceDomain.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (j0 : ℕ)
    (a : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (ξ : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.Omega) :
    composition.outer.targetDomain.Decoded :=
  concreteR2GFamRep realization hcard tupleD hδ hδ1 CA
    (fun a' => concreteR2ProjListMsgOf realization hcard tupleD CA dflt hδ hδ1
      (j0 % section18ProjLenBoundGlobal composition δ) a')
    (j0 / section18ProjLenBoundGlobal composition δ) a ξ

/-- **Acceptance on a good edge** (Proposition 18.4, item 1). Let `σ` satisfy `left e.1`, with leaf
projection at `label e.1` equal to `concreteInnerMsgToOuterTarget (msgOf (left e.1) (sampled
leaf))`. Then the edge game `concreteR2EdgeHadamardGame e` accepts the tree prover
`concreteR2TCA … σ` and the path prover `concreteR2PathStrategyGameOfInnerDecodedFam …
(msgOf (left e.1))` at the sampled position and leaf of `e`. This is
`concreteR2_accepts_of_sat_leafProj` at `ξ = label e.1`.

In the paper: when `e` is satisfied and `e_in` reads `σ_{a_out,j}(ξ_out)`, the Tree-Path verifier
accepts. The tree prover is a single node table shared by all leaves; a prover built from the
message at one leaf would be accepted only if `msgOf` took that message at the sampled leaf
too. -/
theorem concreteR2_accept_of_innerSat_fam
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (msgOf : (a_out : (composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
          composition.inner.sourceDomain.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (σ : (composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).SigmaA.Decoded)
    (hsat : (composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.sat
      ((composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1) σ)
    (hproj : composition.outerTree.leafProj (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
        σ ((composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)
      = realization.concreteInnerMsgToOuterTarget
          (msgOf ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
            (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
              ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
              (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1))))) :
    (concreteR2EdgeHadamardGame realization e).accepts
        (concreteR2TCA realization (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          σ hsat
          (msgOf ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)))
        (concreteR2PathStrategyGameOfInnerDecodedFam realization
          (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          (msgOf ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
          (concreteR2DefaultOuterPoint realization))
        (section18TreePathPositionAt composition (ConcreteR2Geom realization hcard) tupleD e)
        (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) :=
  -- `concreteR2_accepts_of_sat_leafProj` at `a_out := left e.1`, `ξ := label e.1`; the sampled
  -- leaf is `omegaToLeaf (readerOmega (label e.1))`.
  concreteR2_accepts_of_sat_leafProj realization (ConcreteR2OuterTuple realization tupleD)
    ((composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
    σ hsat
    (msgOf ((composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
    ((composition.outer.instanceOf (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)
    hproj
    (section18TreePathPositionAt composition (ConcreteR2Geom realization hcard) tupleD e)

/-- **The bad event of Proposition 18.4(b) over all candidates.** With
`L = section18ProjLenBoundGlobal composition δ` (`l'_in` in the paper), the edge `e` is in the event
when, for some candidate index `jcand < L`, it lies in the event `concreteR2TargetUnexplainedRep`
for the candidate family `concreteR2ProjListMsgOf … jcand`. The event may not depend on the read
message `fin` (or on its index `i0`), so it ranges over all candidates. Outside it, the
per-candidate event fails for every candidate, in particular for the one where `fin` sits. Its
probability is at most `δ` (`concreteR2TargetUnexplainedRepUnion_bound`). -/
noncomputable def concreteR2TargetUnexplainedRepUnion
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (dflt : composition.inner.sourceDomain.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD) : Prop :=
  ∃ jcand : Fin (section18ProjLenBoundGlobal composition δ),
    concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA
      (concreteR2ProjListMsgOf realization hcard tupleD CA dflt hδ hδ1 jcand.1) e

/-- **The bad event has probability at most `δ`** (Proposition 18.4(b)), for `0 < δ`. Union bound
(`Probability.eventProb_exists_le_sum`) over the `L = section18ProjLenBoundGlobal composition δ`
candidates, each of probability at most `section18InnerThreshold' composition δ = δ/(L+1)` by
`concreteR2_unexplainedLeaf_eventProb_le_rep`; and `L · δ/(L+1) ≤ δ`. -/
theorem concreteR2TargetUnexplainedRepUnion_bound
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (dflt : composition.inner.sourceDomain.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδ0 : 0 < δ) :
    @Probability.eventProb (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).Edge
        (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).fintypeEdge
        (concreteR2TargetUnexplainedRepUnion realization hcard tupleD CA dflt hδ hδ1) ≤ δ := by
  classical
  let := (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).fintypeEdge
  -- Union bound: eventProb (∃ jcand, E jcand) ≤ ∑ eventProb (E jcand) ≤ L · threshold ≤ δ.
  have hsum := Probability.eventProb_exists_le_sum
    (Ω := (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).Edge)
    (ι := Fin (section18ProjLenBoundGlobal composition δ))
    (E := fun jcand e => concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA
      (concreteR2ProjListMsgOf realization hcard tupleD CA dflt hδ hδ1 jcand.1) e)
  have hper : ∀ jcand : Fin (section18ProjLenBoundGlobal composition δ),
      @Probability.eventProb (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).Edge
          (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).fintypeEdge
          (fun e => concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA
            (concreteR2ProjListMsgOf realization hcard tupleD CA dflt hδ hδ1 jcand.1) e)
        ≤ section18InnerThreshold' composition δ := fun jcand =>
    concreteR2_unexplainedLeaf_eventProb_le_rep realization hcard tupleD hδ hδ1 CA
      (concreteR2ProjListMsgOf realization hcard tupleD CA dflt hδ hδ1 jcand.1)
  have hsumthr :
      (∑ jcand : Fin (section18ProjLenBoundGlobal composition δ),
          @Probability.eventProb (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).Edge
            (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).fintypeEdge
            (fun e => concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA
              (concreteR2ProjListMsgOf realization hcard tupleD CA dflt hδ hδ1 jcand.1) e))
        ≤ (section18ProjLenBoundGlobal composition δ : ℝ)
            * section18InnerThreshold' composition δ := by
    calc (∑ jcand : Fin (section18ProjLenBoundGlobal composition δ),
            @Probability.eventProb (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).Edge
              (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).fintypeEdge
              (fun e => concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA
                (concreteR2ProjListMsgOf realization hcard tupleD CA dflt hδ hδ1 jcand.1) e))
          ≤ ∑ _jcand : Fin (section18ProjLenBoundGlobal composition δ),
              section18InnerThreshold' composition δ :=
            Finset.sum_le_sum (fun jcand _ => hper jcand)
      _ = (section18ProjLenBoundGlobal composition δ : ℝ)
            * section18InnerThreshold' composition δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            ring
  have hthr : (section18ProjLenBoundGlobal composition δ : ℝ)
        * section18InnerThreshold' composition δ ≤ δ := by
    unfold section18InnerThreshold'
    have hpos : (0 : ℝ) < (section18ProjLenBoundGlobal composition δ : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) (section18ProjLenBoundGlobal composition δ); linarith
    rw [mul_div_assoc'] at *
    rw [div_le_iff₀ hpos]
    have hle : (section18ProjLenBoundGlobal composition δ : ℝ)
        ≤ (section18ProjLenBoundGlobal composition δ : ℝ) + 1 := by linarith
    nlinarith [hle, le_of_lt hδ0, Nat.cast_nonneg (α := ℝ) (section18ProjLenBoundGlobal composition δ)]
  exact le_trans hsum (le_trans hsumthr hthr)

/-- If `CA (a_out, a_in)` satisfies the composed vertex (`hSat`) and `node` is a prefix node
(`hlt : node.1.1 < depth`), then `chosenSatNodeValPerAout … a_in node` is the witness node table
`hSat.choose` at `node`, transported by `valueEquivOfEq inner_sourceDomain_eq_code`. -/
theorem chosenSatNodeValPerAout_prefix_value
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (a_out : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (msgOf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
        a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (a_in : composition.inner.uniformStructure.A)
    (node : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Node)
    (hSat : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).sat
        (a_out, a_in) (CA (a_out, a_in)))
    (hlt : node.1.1 <
      (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).depth) :
    let := realization.fieldF
    let := realization.fieldL
    let := realization.fintypeF
    let := realization.fintypeL
    let := realization.decEqF
    let := realization.decEqL
    chosenSatNodeValPerAout realization hcard tupleD CA a_out msgOf a_in node
      = FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
          (hSat.choose node) := by
  classical
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  unfold chosenSatNodeValPerAout
  rw [dite_eq_left hSat]
  exact dite_eq_left hlt

/-- If `CA (a_out, a_in)` satisfies the composed vertex (`hSat`) and `node` is on the leaf row
(`hnlt : ¬ node.1.1 < depth`), then `chosenSatNodeValPerAout … a_in node` is the path functional
`concreteR2PathAnswerOfInnerDecoded (msgOf (nodeCanonicalLeaf node))` at the default outer point,
evaluated at the coordinate `concreteR2InnerLeftCoord a_in`. -/
theorem chosenSatNodeValPerAout_leafRow_value
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (a_out : (composition.outer.instanceOf
      (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (msgOf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
        a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (a_in : composition.inner.uniformStructure.A)
    (node : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Node)
    (hSat : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).sat
        (a_out, a_in) (CA (a_out, a_in)))
    (hnlt : ¬ node.1.1 <
      (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).depth) :
    let := realization.fieldF
    let := realization.fieldL
    let := realization.fintypeF
    let := realization.fintypeL
    let := realization.decEqF
    let := realization.decEqL
    chosenSatNodeValPerAout realization hcard tupleD CA a_out msgOf a_in node
      = concreteR2PathAnswerOfInnerDecoded realization
          (msgOf ((composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
            a_out).nodeCanonicalLeaf node))
          (concreteR2DefaultOuterPoint realization)
          (concreteR2InnerLeftCoord realization hcard a_in) := by
  classical
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  unfold chosenSatNodeValPerAout
  rw [dite_eq_left hSat]
  exact dite_eq_right hnlt

/-- At a leaf-row index `h` (`¬ h < depth`), the path prover
`concreteR2PathStrategyRepeatedFam … msgOf defaultPoint` answers, at `leaf`, the path functional
of `msgOf leaf` at `defaultPoint`. The analogue for the Hadamard game is
`concreteR2PathStrategyGameOfInnerDecodedFam_last_value`. -/
theorem concreteR2PathStrategyRepeatedFam_last_value
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (a_out : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A)
    (msgOf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
      composition.inner.sourceDomain.Decoded)
    (defaultPoint : composition.outer.targetDomain.Point)
    (leaf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf)
    (h : Fin ((concreteR2RepeatedGame realization hcard tupleD a_out).depth + 1))
    (hnlt : ¬ h.1 < composition.outer.params.depth) :
    let := realization.fieldF
    let := realization.fieldL
    let := realization.fintypeF
    let := realization.fintypeL
    let := realization.decEqF
    let := realization.decEqL
    concreteR2PathStrategyRepeatedFam realization hcard tupleD a_out msgOf defaultPoint leaf h
      = concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf) defaultPoint := by
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  show (by
      let := realization.fieldF
      let := realization.fieldL
      let := realization.fintypeF
      let := realization.fintypeL
      let := realization.decEqF
      let := realization.decEqL
      by_cases hh : h.1 < composition.outer.params.depth
      · exact concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf)
          (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD) a_out leaf
            ⟨h.1, hh⟩)
      · exact concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf) defaultPoint)
    = concreteR2PathAnswerOfInnerDecoded realization (msgOf leaf) defaultPoint
  rw [dite_eq_right hnlt]

/-- **The path-slot read identity** (proof of Proposition 18.4; the path-slot analogue of the
vertex-slot identity `readBridge_ofConcreteRMHadCodewords`). On an edge `e` whose inner reader
reads `fin` (`hReads`), the value of the sampled inner left vertex at the path slot of depth `h`,
transported to `L` by `valueEquivOfEq inner_sourceDomain_eq_code`, equals the path functional
`concreteR2PathAnswerOfInnerDecoded fin (pointSpec … sampledLeaf h)` evaluated at the coordinate
`concreteR2InnerLeftCoord (left e.2)` of the sampled inner left vertex.

Proof: `hReads` at the path slot gives the value of `fin` at the queried point; by
`section18FiberTuple_pathSlot_eq_treePathSample` that point is the RM-Hadamard code point
`(pointSpec …, y)`, and `concreteR2PathAnswerOfInnerDecoded_apply`, `decodedEquivOfEq_apply` and
`innerPointEquiv_code` identify the path functional with the same value. -/
theorem concreteR2_pathSlotRead_eq_codeword
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (CB : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).B →
      composition.inner.uniformStructure.SigmaB.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (fin : composition.inner.sourceDomain.Decoded)
    (hReads :
      (section18InnerGeneric composition
          (section18FiberTuple composition (ConcreteR2Geom realization hcard) tupleD e.1)).evalGraph.ReadsUnder
          (section18InducedInnerCA composition (ConcreteR2Geom realization hcard) tupleD e.1 CA)
          (section18InducedInnerCB composition (ConcreteR2Geom realization hcard) tupleD e.1 CB)
          e.2 fin)
    (h : Fin composition.outer.params.depth) :
    let := realization.fieldF
    let := realization.fieldL
    let := realization.fintypeF
    let := realization.fintypeL
    let := realization.decEqF
    let := realization.decEqL
    FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
        ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).eval
          ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left e.2)
          (section18InducedInnerCA composition (ConcreteR2Geom realization hcard) tupleD e.1 CA
            ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left e.2))
          (section18PathSlot composition h))
      = concreteR2PathAnswerOfInnerDecoded realization fin
          (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD)
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
            (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) h)
          (concreteR2InnerLeftCoord realization hcard
            ((section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left e.2)) := by
  classical
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  set geom := ConcreteR2Geom realization hcard with hgeom
  set a_in := (section18InnerInstance composition geom tupleD e.1).left e.2 with ha_in
  -- (1) The inner read at the path slot: `eval … pathSlot h = fin.1 (queried path point)`.
  have hslot := hReads (section18PathSlot composition h)
  have hEval :
      (section18InnerInstance composition geom tupleD e.1).eval a_in
          (section18InducedInnerCA composition geom tupleD e.1 CA a_in)
          (section18PathSlot composition h)
        = fin.1 (section18FiberTuple composition geom tupleD e.1
            (composition.inner.uniformStructure.tupleIndex a_in)
            (section18PathSlot composition h)) := by
    simpa [section18InnerInstance, section18InnerInstanceAt, section18InnerGeneric,
      section18InducedInnerCA, section18ComposedGraph, section18FiberTuple,
      RightRegularRMHadLRConstructionAlgorithm.output, UniformLeftReaderLDRC.toLeftReader,
      UniformLeftReaderLDRC.constraintGraph, LeftReaderLDRC.toGeneric,
      LeftComposableEvaluationGraph.toGeneric, LeftComposableEvaluationGraph.EdgeReads,
      LeftComposableEvaluationGraph.VertexReads, hgeom,
      ha_in] using hslot
  -- (2) The queried path point is the §15 RM◇Had code point `(pointSpec, y)`.
  have hpt :
      section18FiberTuple composition geom tupleD e.1
          (composition.inner.uniformStructure.tupleIndex a_in)
          (section18PathSlot composition h)
        = geom.innerPointEquiv.symm
            (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD)
              ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
              (section18TreePathLeafAt composition geom tupleD e.1) h,
              section18TreePathPositionAt composition geom tupleD e) := by
    have := section18FiberTuple_pathSlot_eq_treePathSample composition geom tupleD e h
    simpa [ha_in] using this
  -- (3) The position half is exactly `concreteR2InnerLeftCoord … a_in`.
  have hpos :
      section18TreePathPositionAt composition geom tupleD e
        = concreteR2InnerLeftCoord realization hcard a_in := by
    rfl
  -- (4) Reduce LHS to `valueEquivOfEq inner_sourceDomain_eq_code (fin.1 innerPoint)` (eval read +
  -- code-point identity), and the RHS path answer to the same transported symbol.
  rw [hEval, hpt]
  rw [hpos]
  -- Unfold the path functional to the transported value of `fin` at a code point.
  rw [concreteR2PathAnswerOfInnerDecoded_apply]
  refine Eq.trans ?_
    (FunctionDomain.decodedEquivOfEq_apply realization.inner_sourceDomain_eq_code fin _).symm
  refine congrArg (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code) ?_
  refine congrArg fin.1 ?_
  -- The two code points agree: apply `innerPointEquiv_code` at
  -- `innerPointEquiv.symm (p0, y0)`.
  set p0 := composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD)
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
      (section18TreePathLeafAt composition geom tupleD e.1) h with hp0
  set y0 := concreteR2InnerLeftCoord realization hcard a_in with hy0
  have hcode := realization.innerPointEquiv_code
    (realization.innerPointEquiv.symm (p0, y0))
  rw [Equiv.apply_symm_apply] at hcode
  apply (FunctionDomain.pointEquivOfEq realization.inner_sourceDomain_eq_code).injective
  exact hcode.symm.trans (Equiv.apply_symm_apply _ _).symm

/-- **The per-vertex path-slot reads property** (proof of Proposition 18.4). On an edge `e`
satisfied by `CA, CB` (`hSatComposed`) whose inner reader reads `fin` (`hReads`), where `fin` is
the message `msgOf` at the sampled leaf (`hReadEq`), `Section18PathSlotReadsCommitmentPerAout …
CA e msgOf` holds: at every depth along the sampled leaf, the node table
`chosenSatNodeValPerAout … (left e.1) msgOf ((inner).left e.2)` equals the encoded answer of the
path prover `concreteR2PathStrategyRepeatedFam … msgOf` at the sampled position. It is the
hypothesis `hreads` of `concreteR2_explainedIndexRep` and
`concreteR2Sigma0Rep_leafProj_eq_innerMsgToOuterTarget`.

At a prefix depth the proof uses the witness of the composed satisfaction and the read identity
`concreteR2_pathSlotRead_eq_codeword`; on the leaf row both sides are the path functional of
`msgOf (sampled leaf)` at the default point. -/
theorem concreteR2_pathSlotReadsCommitmentPerAout
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (CB : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).B →
      composition.inner.uniformStructure.SigmaB.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (fin : composition.inner.sourceDomain.Decoded)
    (msgOf : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).Leaf →
      composition.inner.sourceDomain.Decoded)
    (hSatComposed :
      (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).SatisfiesEdgeUnder
        CA CB e)
    (hReads :
      (section18InnerGeneric composition
          (section18FiberTuple composition (ConcreteR2Geom realization hcard) tupleD e.1)).evalGraph.ReadsUnder
          (section18InducedInnerCA composition (ConcreteR2Geom realization hcard) tupleD e.1 CA)
          (section18InducedInnerCB composition (ConcreteR2Geom realization hcard) tupleD e.1 CB)
          e.2 fin)
    (hReadEq :
      msgOf (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) = fin) :
    Section18PathSlotReadsCommitmentPerAout realization hcard tupleD CA e msgOf := by
  classical
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  intro h
  -- `a_out` occurs in types (it determines the tree of `concreteR2RepeatedGame`), so only the
  -- other terms are abbreviated with `set`.
  set a_in := (section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).left e.2
    with ha_in
  set sampledLeaf := section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1
    with hsampledLeaf
  by_cases hh : h.1 < composition.outer.params.depth
  · -- Prefix depth: the witness of the composed satisfaction and
    -- `concreteR2_pathSlotRead_eq_codeword`.
    have hSat : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).sat
        ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1, a_in)
          (CA ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1, a_in)) :=
      hSatComposed.1
    -- The node at depth `h` is a prefix node (`node.1.1 = h.1 < depth`).
    have hlt : ((concreteR2RepeatedGame realization hcard tupleD
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
          sampledLeaf h).1.1 <
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth := by
      rw [composition.outerTree.treeShape_depth_eq (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)]
      exact hh
    -- (A) reduce LHS to the §15-transported chosen sat node table at the leaf node.
    rw [chosenSatNodeValPerAout_prefix_value realization hcard tupleD CA
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1) msgOf a_in
      ((concreteR2RepeatedGame realization hcard tupleD
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
        sampledLeaf h) hSat hlt]
    -- The witness node table of `hSat` at the sampled path node is the inner value at the path
    -- slot.
    have hchoose :
        hSat.choose ((concreteR2RepeatedGame realization hcard tupleD
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
          sampledLeaf h)
          = (section18InnerInstance composition (ConcreteR2Geom realization hcard) tupleD e.1).eval
              a_in
              (section18InducedInnerCA composition (ConcreteR2Geom realization hcard) tupleD e.1 CA
                a_in)
              (section18PathSlot composition ⟨h.1, hh⟩) :=
      (hSat.choose_spec
        ((ConcreteR2Geom realization hcard).readerOmega (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1))
        ⟨h.1, hh⟩).symm
    rw [hchoose]
    -- (B) the path-slot read identity: transported eval = path answer at `innerLeftCoord a_in`.
    rw [concreteR2_pathSlotRead_eq_codeword realization hcard tupleD CA CB e fin hReads ⟨h.1, hh⟩]
    -- (C) the RHS: path strategy prefix value = path answer of `msgOf sampledLeaf = fin`.
    have hC :
        (concreteR2PathStrategyRepeatedFam realization hcard tupleD
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1) msgOf
            (concreteR2DefaultOuterPoint realization) sampledLeaf h)
          = concreteR2PathAnswerOfInnerDecoded realization (msgOf sampledLeaf)
              (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                sampledLeaf ⟨h.1, hh⟩) := by
      have hpv := concreteR2PathStrategyRepeatedFam_prefix_value realization hcard tupleD
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
        msgOf (concreteR2DefaultOuterPoint realization) sampledLeaf ⟨h.1, hh⟩
      rw [Fin.eta] at hpv
      exact hpv
    rw [hC, hReadEq]
    -- The repeated game encodes `g` at `a_in` as `g (concreteR2InnerLeftCoord a_in)`.
    rfl
  · -- Leaf row (`h.1 = depth`): both sides are the path functional of `msgOf sampledLeaf` at
    -- the default point: the leaf-row node recovers its leaf (`nodeCanonicalLeaf_nodeAt_depth`).
    have hSat : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).sat
        ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1, a_in)
          (CA ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1, a_in)) :=
      hSatComposed.1
    -- The node at depth `h` is not a prefix node (`node.1.1 = h.1 = depth`, not `< depth`).
    have hnlt : ¬ ((concreteR2RepeatedGame realization hcard tupleD
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
          sampledLeaf h).1.1 <
        (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth := by
      rw [composition.outerTree.treeShape_depth_eq (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)]
      exact hh
    -- `h = ⟨depth, _⟩` (the leaf row): `h.1 = depth` from `¬ h.1 < depth` and `h.1 ≤ depth`.
    have hhle : h.1 ≤ composition.outer.params.depth := by
      have h2 : h.1 < (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth + 1 := h.2
      rw [composition.outerTree.treeShape_depth_eq] at h2
      exact Nat.lt_succ_iff.mp h2
    have hdepth : h.1 = composition.outer.params.depth :=
      le_antisymm hhle (Nat.le_of_not_lt hh)
    -- (A) Reduce the left side to the leaf-row path functional of `msgOf (nodeCanonicalLeaf …)`.
    rw [chosenSatNodeValPerAout_leafRow_value realization hcard tupleD CA
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1) msgOf a_in
      ((concreteR2RepeatedGame realization hcard tupleD
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
        sampledLeaf h) hSat hnlt]
    -- The leaf-row node recovers its leaf (`nodeCanonicalLeaf_nodeAt_depth`).
    have hcl : (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeCanonicalLeaf
        ((concreteR2RepeatedGame realization hcard tupleD
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
          sampledLeaf h) = sampledLeaf := by
      have hh' : h = ⟨(composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth,
          Nat.lt_succ_self _⟩ := by
        apply Fin.ext
        show h.1 = (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth
        rw [composition.outerTree.treeShape_depth_eq]
        exact hdepth
      rw [hh']
      exact nodeCanonicalLeaf_nodeAt_depth sampledLeaf
    rw [hcl]
    -- (C) the RHS path prover at the leaf row = path answer of `msgOf sampledLeaf` at defaultPoint.
    rw [concreteR2PathStrategyRepeatedFam_last_value realization hcard tupleD
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
      msgOf (concreteR2DefaultOuterPoint realization) sampledLeaf h hh]
    -- The repeated game encodes `g` at `a_in` as `g (concreteR2InnerLeftCoord a_in)`.
    rfl

/-- The index arithmetic for the two indices of Proposition 18.4(b). Let
`L = section18ProjLenBoundGlobal composition δ` (`l'_in` in the paper) and
`M = 2 / δ_T ^ (2 ^ depth)` with `δ_T = section18InnerThreshold' composition δ`. If `0 < δ`,
`jcand < L`, `jrep < repListLen` and `(repListLen : ℝ) ≤ M`, then the flattened index
`jrep * L + jcand` is less than `section18TargetOuterListLen composition δ = ⌈L · M⌉₊`. The real
bound on `repListLen` is what is used: `jrep * L + jcand < (jrep + 1) · L ≤ M · L ≤ ⌈L · M⌉₊`. -/
theorem concreteR2_flattenFits
    {composition : Section18CompositionInput} {δ : ℝ} (hδ0 : 0 < δ)
    {L repListLen jrep jcand : ℕ}
    (hjcand : jcand < L)
    (hjrep : jrep < repListLen)
    (hL : L = section18ProjLenBoundGlobal composition δ)
    (hReal : (repListLen : ℝ)
      ≤ 2 / (section18InnerThreshold' composition δ) ^ (2 ^ composition.outer.params.depth : ℕ)) :
    jrep * L + jcand < section18TargetOuterListLen composition δ := by
  set din : ℝ := section18InnerThreshold' composition δ with hdin
  set M : ℝ := 2 / din ^ (2 ^ composition.outer.params.depth : ℕ) with hM
  have hdin0 : 0 < din := section18InnerThreshold'_pos composition hδ0
  have hpow0 : 0 < din ^ (2 ^ composition.outer.params.depth : ℕ) := pow_pos hdin0 _
  have hMnonneg : 0 ≤ M := by rw [hM]; positivity
  -- (jrep+1 : ℝ) ≤ repListLen ≤ M
  have hjrep1 : (jrep + 1 : ℝ) ≤ M := by
    have hnat : jrep + 1 ≤ repListLen := Nat.succ_le_of_lt hjrep
    have : ((jrep + 1 : ℕ) : ℝ) ≤ (repListLen : ℝ) := by exact_mod_cast hnat
    have hcast : ((jrep + 1 : ℕ) : ℝ) = (jrep : ℝ) + 1 := by push_cast; ring
    rw [hcast] at this
    exact le_trans this hReal
  -- (j0 : ℝ) = jrep*L + jcand < (jrep+1)*L ≤ M*L = L*M
  have hLnonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hj0real : ((jrep * L + jcand : ℕ) : ℝ) < (L : ℝ) * M := by
    have hjcandlt : (jcand : ℝ) < (L : ℝ) := by exact_mod_cast hjcand
    have hstep : ((jrep * L + jcand : ℕ) : ℝ) < ((jrep : ℝ) + 1) * (L : ℝ) := by
      push_cast
      nlinarith [hjcandlt, hLnonneg]
    have hstep2 : ((jrep : ℝ) + 1) * (L : ℝ) ≤ M * (L : ℝ) :=
      mul_le_mul_of_nonneg_right hjrep1 hLnonneg
    calc ((jrep * L + jcand : ℕ) : ℝ) < ((jrep : ℝ) + 1) * (L : ℝ) := hstep
      _ ≤ M * (L : ℝ) := hstep2
      _ = (L : ℝ) * M := by ring
  -- targetOuterListLen = ⌈L*M⌉₊, and (j0:ℝ) < L*M ≤ ⌈L*M⌉₊
  have htarget : (section18TargetOuterListLen composition δ : ℝ)
      = ((⌈(section18ProjLenBoundGlobal composition δ : ℝ) * M⌉₊ : ℕ) : ℝ) := by
    rw [hM]; rfl
  have hLeq : (L : ℝ) * M = (section18ProjLenBoundGlobal composition δ : ℝ) * M := by rw [hL]
  have hfinal : ((jrep * L + jcand : ℕ) : ℝ) < (section18TargetOuterListLen composition δ : ℝ) := by
    calc ((jrep * L + jcand : ℕ) : ℝ) < (L : ℝ) * M := hj0real
      _ = (section18ProjLenBoundGlobal composition δ : ℝ) * M := hLeq
      _ ≤ ((⌈(section18ProjLenBoundGlobal composition δ : ℝ) * M⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      _ = (section18TargetOuterListLen composition δ : ℝ) := htarget.symm
  exact_mod_cast hfinal

/-- The projection identity on explained edges for the flattened candidate family (proof of
Proposition 18.4(b)). Suppose the composed edge `e` is satisfied by `CA`, `CB` (`hSatComposed`),
the inner fiber edge `e.2` reads `fin` (`hReads`), `fin` lies in the projection list
`section18ProjList … e.1` (`hmem`), and `e` is outside the bad event
`concreteR2TargetUnexplainedRepUnion` (`hNot`). Then for some index
`j0 < section18TargetOuterListLen composition δ`, the family `concreteR2GFamRepUnion … j0` at the
left vertex and label of the outer edge `e.1` equals `innerMsgToOuterTarget fin`.

Proof: let `jcand < L` be the position of `fin` in the projection list
(`section18ProjList_len_le_global`); the candidate family `concreteR2ProjListMsgOf … jcand` takes
the value `fin` at the sampled leaf (`concreteR2ProjListMsgOf_queriedLeaf`), and the path slots
read it (`concreteR2_pathSlotReadsCommitmentPerAout`). Since `e` is outside the bad event for
`jcand`, `concreteR2_explainedIndexRep_tight` gives a tree-extraction index `jrep` with consistent
readout, and `concreteR2Sigma0Rep_leafProj_of_readout` computes the leaf projection at `jrep`. The
index `j0 = jrep · L + jcand` is in range by `concreteR2_flattenFits` and
`concreteR2AssignmentsRep_length_le_real`. -/
theorem concreteR2GFamRepUnion_explainedBranch
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount)
    (tupleD : ConcreteR2TupleD realization hcard)
    (CB : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).B →
      composition.inner.uniformStructure.SigmaB.Decoded)
    {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1)
    (hδ0 : 0 < δ)
    (CA : (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).A →
      (section18ComposedSigmaA composition).Decoded)
    (dflt : composition.inner.sourceDomain.Decoded)
    (e : section18ComposedEdge composition (ConcreteR2Geom realization hcard) tupleD)
    (fin : composition.inner.sourceDomain.Decoded)
    (hSatComposed :
      (section18ComposedGraph composition (ConcreteR2Geom realization hcard) tupleD).SatisfiesEdgeUnder
        CA CB e)
    (hmem : fin ∈ section18ProjList composition (ConcreteR2Geom realization hcard) tupleD CA
      hδ hδ1 e.1)
    (hReads :
      (section18InnerGeneric composition
          (section18FiberTuple composition (ConcreteR2Geom realization hcard) tupleD e.1)).evalGraph.ReadsUnder
          (section18InducedInnerCA composition (ConcreteR2Geom realization hcard) tupleD e.1 CA)
          (section18InducedInnerCB composition (ConcreteR2Geom realization hcard) tupleD e.1 CB)
          e.2 fin)
    (hNot : ¬ concreteR2TargetUnexplainedRepUnion realization hcard tupleD CA dflt hδ hδ1 e) :
    ∃ j0 ∈ List.range (section18TargetOuterListLen composition δ),
      concreteR2GFamRepUnion realization hcard tupleD CA dflt hδ hδ1 j0
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)
        = realization.concreteInnerMsgToOuterTarget fin := by
  classical
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let := concreteR2LinFintype realization
  set L := section18ProjLenBoundGlobal composition δ with hLdef
  -- (1) the candidate index `jcand < L` of `fin` in `projList`.
  set projList := section18ProjList composition (ConcreteR2Geom realization hcard) tupleD CA
    hδ hδ1 e.1 with hprojList
  set jcand := projList.idxOf fin with hjcand
  have hjcand_lt_len : jcand < projList.length := List.idxOf_lt_length_iff.mpr hmem
  have hLen_le : (projList.length : ℝ) ≤ (L : ℝ) := by
    rw [hLdef]
    exact section18ProjList_len_le_global composition (ConcreteR2Geom realization hcard) tupleD
      CA CB hδ hδ1 e.1
  have hjcand_lt : jcand < L := by
    have h1 : (jcand : ℝ) < (projList.length : ℝ) := by exact_mod_cast hjcand_lt_len
    have h2 : (jcand : ℝ) < (L : ℝ) := lt_of_lt_of_le h1 hLen_le
    exact_mod_cast h2
  have hgetD_fin : projList.getD jcand dflt = fin := by
    rw [hjcand, List.getD_eq_getElem?_getD, List.getElem?_idxOf hmem]; rfl
  -- the candidate message family.
  set msgF : (a_out : (composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.A) →
      (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD) a_out).Leaf →
        composition.inner.sourceDomain.Decoded :=
    fun a' => concreteR2ProjListMsgOf realization hcard tupleD CA dflt hδ hδ1 jcand a' with hmsgF
  -- the sampled leaf and the queried-leaf candidate identity `msgF (left e)(sampled leaf) = fin`.
  have hqleaf : msgF ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
      (section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1) = fin := by
    simp only [hmsgF]
    rw [show section18TreePathLeafAt composition (ConcreteR2Geom realization hcard) tupleD e.1
        = composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
            ((composition.outer.instanceOf
              (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)) from rfl]
    rw [concreteR2ProjListMsgOf_queriedLeaf realization hcard tupleD CA dflt hδ hδ1 jcand e]
    rw [← hprojList]; exact hgetD_fin
  -- (2) The path-slot reads property for the vertex-keyed tree prover.
  have hreads : Section18PathSlotReadsCommitmentPerAout realization hcard tupleD CA e
      (msgF ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)) :=
    concreteR2_pathSlotReadsCommitmentPerAout realization hcard tupleD CA CB e fin
      (msgF ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
      hSatComposed hReads hqleaf
  -- (3) `e` is outside the bad event for the candidate `jcand`.
  have hNotRep : ¬ concreteR2TargetUnexplainedRep realization hcard tupleD hδ hδ1 CA msgF e := by
    intro hbad
    exact hNot ⟨⟨jcand, hjcand_lt⟩, hbad⟩
  -- A tree-extraction index `jrep` with consistent readout.
  obtain ⟨jrep, hjrep_lt, hcons⟩ :=
    concreteR2_explainedIndexRep_tight realization hcard tupleD hδ hδ1 CA msgF e hreads hNotRep
  -- The readout consistency in the form `concreteR2Sigma0Rep_leafProj_of_readout` takes: the
  -- path prover at a prefix node gives the path answer.
  have hreadout : ∀ h : Fin composition.outer.params.depth,
      concreteR2NaRep realization hcard tupleD hδ hδ1 CA msgF jrep
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
          ((composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
              ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).nodeAt
            (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
              ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
              (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)))
            ⟨h.1, by
              rw [composition.outerTree.treeShape_depth_eq (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)]
              exact Nat.lt_succ_of_lt h.2⟩)
        = concreteR2PathAnswerOfInnerDecoded realization
            (msgF ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
              (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                  ((composition.outer.instanceOf
                    (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1))))
            (composition.outerTree.pointSpec (ConcreteR2OuterTuple realization tupleD)
              ((composition.outer.instanceOf
                (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
              (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
                ((composition.outer.instanceOf
                  (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
                (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
                  ((composition.outer.instanceOf
                    (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)))
              h) := by
    intro h
    have key := hcons ⟨h.1, by
        change h.1 < (composition.outerTree.treeShape (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).depth + 1
        rw [composition.outerTree.treeShape_depth_eq (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)]
        exact Nat.lt_succ_of_lt h.2⟩
    refine key.trans ?_
    exact concreteR2PathStrategyRepeatedFam_prefix_value realization hcard tupleD
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
      (msgF ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
      (concreteR2DefaultOuterPoint realization)
      (composition.outerTree.omegaToLeaf (ConcreteR2OuterTuple realization tupleD)
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
        (composition.outerTree.readerOmega (ConcreteR2OuterTuple realization tupleD)
          ((composition.outer.instanceOf
            (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1))) h
  -- (4) the projection core at the tight index `jrep`.
  have hkey := concreteR2Sigma0Rep_leafProj_of_readout realization hcard tupleD hδ1 hδ CA msgF e
    jrep hreadout
  -- (5) `j0 := jrep * L + jcand` lies in `range (section18TargetOuterListLen composition δ)`.
  have hrepReal : ((concreteR2AssignmentsRep realization hcard tupleD hδ hδ1 CA msgF
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)).length : ℝ)
      ≤ 2 / (section18InnerThreshold' composition δ) ^ (2 ^ composition.outer.params.depth : ℕ) :=
    concreteR2AssignmentsRep_length_le_real realization hcard tupleD hδ hδ1 CA msgF
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
  have hfit : jrep * L + jcand < section18TargetOuterListLen composition δ :=
    concreteR2_flattenFits hδ0 hjcand_lt hjrep_lt hLdef hrepReal
  refine ⟨jrep * L + jcand, List.mem_range.mpr hfit, ?_⟩
  -- (6) Decode `j0` as `(jrep, jcand)`; conclude by the projection and candidate identities.
  have hmod : (jrep * L + jcand) % L = jcand := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hjcand_lt]
  have hdiv : (jrep * L + jcand) / L = jrep := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < L), Nat.div_eq_of_lt hjcand_lt,
      Nat.zero_add]
  show concreteR2GFamRep realization hcard tupleD hδ hδ1 CA
      (fun a' => concreteR2ProjListMsgOf realization hcard tupleD CA dflt hδ hδ1
        ((jrep * L + jcand) % section18ProjLenBoundGlobal composition δ) a')
      ((jrep * L + jcand) / section18ProjLenBoundGlobal composition δ)
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)
    = realization.concreteInnerMsgToOuterTarget fin
  rw [← hLdef, hmod, hdiv]
  -- At `jrep`, `concreteR2GFamRep` is by definition the leaf projection of `concreteR2Sigma0Rep`.
  show composition.outerTree.leafProj (ConcreteR2OuterTuple realization tupleD)
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1)
      (concreteR2Sigma0Rep realization hcard tupleD hδ hδ1 CA msgF jrep
        ((composition.outer.instanceOf
          (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.left e.1))
      ((composition.outer.instanceOf
        (ConcreteR2OuterTuple realization tupleD)).evalGraph.graph.label e.1)
    = realization.concreteInnerMsgToOuterTarget fin
  exact hkey.trans (congrArg realization.concreteInnerMsgToOuterTarget hqleaf)

/--
Proposition 18.4(b) for `ConcreteR2Geom`: for every outer tuple family `tupleD`, right
assignment `CB` and `δ` with `deltaMin ≤ δ < 1`, `Section18OuterTargetSatWithUnexplained` holds
with inner threshold `section18InnerThreshold' composition δ`. That is, there are target outer
assignments and a Tree-Path unexplained event of probability at most `δ`; outside that event, a
surviving read edge has the paper's two indices `i0 ∈ [l_in]` and `j0 ∈ [l_in^*]`.

The target assignments come from the flattened candidate family `concreteR2GFamRepUnion`; they
satisfy the outer vertices by `concreteR2GFamRep_hsat` (Proposition 18.4(a)); the unexplained
event is `concreteR2TargetUnexplainedRepUnion` (`concreteR2TargetUnexplainedRepUnion_bound`); and
the projection identity on explained edges is `concreteR2GFamRepUnion_explainedBranch`.
`sigma_outerTargetSatWithUnexplained_ofLeafProj` assembles these.
-/
theorem concreteR2_section17_outerAssignments_withUnexplained
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) :
    let geom := ConcreteR2Geom realization hcard
    ∀ (tupleD : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
        geom.composedDomain.Point)
      (CB : (section18ComposedGraph composition geom tupleD).B →
        composition.inner.uniformStructure.SigmaB.Decoded)
      {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1),
      Section18OuterTargetSatWithUnexplained composition geom tupleD CB hδ hδ1
        (δin := section18InnerThreshold' composition δ) := by
  let geom : Section18Geometry composition :=
    ConcreteR2Geom realization hcard
  change ∀ (tupleD : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
        geom.composedDomain.Point)
      (CB : (section18ComposedGraph composition geom tupleD).B →
        composition.inner.uniformStructure.SigmaB.Decoded)
      {δ : ℝ} (hδ : (section18ComposedQuality composition).deltaMin ≤ δ) (hδ1 : δ < 1),
      Section18OuterTargetSatWithUnexplained composition geom tupleD CB hδ hδ1
        (δin := section18InnerThreshold' composition δ)
  intro tupleD CB δ hδ hδ1
  classical
  let := realization.fieldL
  let := realization.fintypeL
  let := realization.decEqL
  let := concreteR2LinFintype realization
  have hδ0 : 0 < δ :=
    lt_of_lt_of_le (section18ComposedQuality composition).deltaMin_pos hδ
  -- The per-edge clause receives the composed-edge satisfaction `hSatComposed`; its first
  -- component gives the path-slot reads property of the projection step
  -- (`concreteR2_pathSlotReadsCommitmentPerAout`, via `concreteR2GFamRepUnion_explainedBranch`).
  exact sigma_outerTargetSatWithUnexplained_ofLeafProj
    (input := composition) (geom := ConcreteR2Geom realization hcard) (tupleD := tupleD)
    composition.outerTree_leafProjSurj
    (fun CA dflt => concreteR2GFamRepUnion realization hcard tupleD CA dflt hδ hδ1)
    CB hδ hδ1 (δin := section18InnerThreshold' composition δ)
    (fun CA dflt j0 a =>
      concreteR2GFamRep_hsat realization hcard tupleD hδ hδ1 CA
        (fun a' => concreteR2ProjListMsgOf realization hcard tupleD CA dflt hδ hδ1
          (j0 % section18ProjLenBoundGlobal composition δ) a')
        (j0 / section18ProjLenBoundGlobal composition δ) a)
    (fun CA dflt => concreteR2TargetUnexplainedRepUnion realization hcard tupleD CA dflt hδ hδ1)
    (fun CA dflt =>
      concreteR2TargetUnexplainedRepUnion_bound realization hcard tupleD CA dflt hδ hδ1 hδ0)
    (fun CA dflt e i0 fin hSatComposed hmem hReads hEq _hInnerSat hNot =>
      hproj_ofLeafProj_explainedBranch
        (input := composition) (geom := ConcreteR2Geom realization hcard) (tupleD := tupleD)
        composition.outerTree_leafProjSurj
        (fun CA dflt => concreteR2GFamRepUnion realization hcard tupleD CA dflt hδ hδ1)
        CB CA dflt e i0 fin hEq
        (concreteR2GFamRepUnion_explainedBranch realization hcard tupleD CB hδ hδ1 hδ0 CA dflt e fin
          hSatComposed hmem hReads hNot))

/--
`Section18Section9` for `ConcreteR2Geom` and every outer tuple family: the read identity is
`readBridge_ofConcreteRMHadCodewords` (the read identity in the proof of Lemma 18.1), and the
target outer assignments with their unexplained event are
`concreteR2_section17_outerAssignments_withUnexplained` (Proposition 18.4).
-/
theorem concreteR2Section9_of_rmHadCodewords
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (hcard : Fintype.card composition.inner.sourceDomain.Point =
      composition.inner.tupleCount) :
    ConcreteR2Section9Family realization hcard := by
  intro tupleD
  refine
    { readBridge := ?_
      outerTargetSat := ?_ }
  · intro CB CA
    exact readBridge_ofConcreteRMHadCodewords realization hcard tupleD CA CB
  · intro CB δ hδ hδ1
    exact concreteR2_section17_outerAssignments_withUnexplained realization hcard
      tupleD CB (δ := δ) hδ hδ1

end Lemma95R2Section18GeometryCore

end

end
end PCP.MRTwoQuery
