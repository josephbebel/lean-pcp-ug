import PCP.MRTwoQuery.Section18.R2Geometry
import PCP.MRTwoQuery.Section9.BinaryDomain
import PCP.MRTwoQuery.Section9.GridAsymptotics
import PCP.MRTwoQuery.Statements.ProducerArithmetic

/-!
# Lemma 9.5: the R2 and R1 data over the §9.3/§9.4 outputs

For §9.5 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error". The proof of Lemma 9.5
is split into two parts: R2, the §18 composition geometry (the decomposition of the codewords
along `FunctionDomain ↔ F^m × L^τ` and the σ-construction for `satisfaction_consistency`), and
R1, the numeric matching facts and the size, block, degree and `δ_min` bounds of the composed
algorithm.

This file defines `Lemma95R2ProducerData`, the R2 data built over the outputs of the §9.3 outer
and §9.4 inner constructions, and proves for it the exponent identities of the eight Lemma 18.1
`δ_min` terms, the final §9.5 `δ_min` witness `Lemma95R2ProducerData.deltaMinBound`, and the
size, block and degree product bounds. `Lemma95R1ProducerData` is the remaining R1 datum, the
source-domain identity.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

/--
The R2 data of Lemma 9.5 over the outputs of the §9.3 and §9.4 constructions.

This links the §9.5 input and the abstract §18 input:
`outerOutput` is the final RM-RR output of Lemma 9.3, `innerOutput` is the right-regular
RM ⋄ Had-LR output of Lemma 9.4, and `composition` is the §18 input whose `outer`/`inner`
graphs are those two algorithms. The equality fields record how the §9.3 and §9.4 inputs are
matched to the §9.5 input, as in the paper. The remaining `geometry` and `section9` fields are
the RM ⋄ Had codeword geometry and per-tuple §9 data over that composition.
-/
structure Lemma95R2ProducerData
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ) where
  outerInput :
    Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile lemma93PolyQ
  outerOutput :
    Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
      outerInput.input
  innerInput : Lemma94InputProfiled family.toRightDegreeReductionProfile
  innerRealization : Lemma94InputProfiledFaithfulRMHadRealization innerInput
  innerOutput : Lemma94OutputProfiled family.toRightDegreeReductionProfile innerInput
  outer_source_eq : outerInput.input.source = input.input.source.rm
  outer_subfieldCard_eq : outerInput.input.subfieldCard = input.input.subfieldKCard
  outer_tupleArity_eq : outerInput.input.tupleArity = input.input.tupleArity
  outer_tupleCount_eq : outerInput.input.tupleCount = input.input.tupleCount
  outer_Delta_eq : outerInput.input.Delta = input.input.Delta
  /-- Lemma 9.5 invokes Lemma 9.4 with the same right-degree reduction parameter `Delta`. -/
  inner_Delta_eq : innerInput.Delta = input.input.Delta
  /-- §18 alignment: the §9.4 inner RM ⋄ Had source has RM part equal to the §9.3 outer
  target `D₁◇`, not to the original RM source. -/
  inner_source_rm_eq : innerInput.source.rm = outerOutput.algorithm.target
  /-- The §9.4 inner keeps the paper's Hadamard subfield cardinality. -/
  inner_subfield_eq : innerInput.source.subfieldCard = input.input.source.subfieldCard
  /-- The §9.4 inner keeps the paper's extension degree. -/
  inner_extensionDegree_eq :
    innerInput.source.extensionDegree = input.input.source.extensionDegree
  /-- §18 arity alignment: `degleft_out * k + depth_out + 1`. -/
  inner_tupleArity_eq :
    innerInput.tupleArity =
      outerOutput.algorithm.params.degLeft * outerOutput.algorithm.tupleArity +
        outerOutput.algorithm.params.depth + 1
  /-- §18 count alignment: one inner instance per point in the outer target's extended
  affine space. -/
  inner_tupleCount_eq :
    innerInput.tupleCount =
      outerOutput.algorithm.target.fieldCard ^ (outerOutput.algorithm.target.dimension + 1)
  compositionCore : Lemma95R2CompositionCoreData outerOutput innerOutput
  composition : Section18CompositionInput
  composition_eq :
    composition =
      compositionCore.toComposition outer_source_eq inner_source_rm_eq inner_subfield_eq
        inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq
  composition_outer_eq : composition.outer = outerOutput.algorithm
  composition_inner_eq : composition.inner = innerOutput.algorithm
  composition_outerDiamond_eq : composition.outerDiamond = input.input.source
  rmHadDomainRealization : Lemma95R2RMHadCodeDomainRealization input composition
  geometry : Section18Geometry composition
  /-- The §18 composed `F^m × L^τ` domain is the realized §9.5 RM-Hadamard source domain. -/
  geometry_composedDomain_eq : geometry.composedDomain = input.input.sourceDomain
  section9 : ∀ tupleD, Section18Section9 composition geometry tupleD

namespace Lemma95R2ProducerData

/--
Build `Lemma95R2ProducerData` from the exact §18 composition core and geometry over that core.

Given the RM-Hadamard `Section18Geometry` and `Section18Section9` over the outputs of the
§9.3/§9.4 constructions, all composition identity fields hold definitionally.
-/
def ofCore
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized
      family.toRightDegreeReductionProfile lemma93PolyQ)
    (outerInput :
      Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
        lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        outerInput.input)
    (innerInput : Lemma94InputProfiled family.toRightDegreeReductionProfile)
    (innerRealization : Lemma94InputProfiledFaithfulRMHadRealization innerInput)
    (innerOutput : Lemma94OutputProfiled family.toRightDegreeReductionProfile innerInput)
    (outer_source_eq : outerInput.input.source = input.input.source.rm)
    (outer_subfieldCard_eq : outerInput.input.subfieldCard = input.input.subfieldKCard)
    (outer_tupleArity_eq : outerInput.input.tupleArity = input.input.tupleArity)
    (outer_tupleCount_eq : outerInput.input.tupleCount = input.input.tupleCount)
    (outer_Delta_eq : outerInput.input.Delta = input.input.Delta)
    (inner_Delta_eq : innerInput.Delta = input.input.Delta)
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
        outerOutput.algorithm.target.fieldCard ^ (outerOutput.algorithm.target.dimension + 1))
    (compositionCore : Lemma95R2CompositionCoreData outerOutput innerOutput)
    (rmHadDomainRealization :
      Lemma95R2RMHadCodeDomainRealization input
        (compositionCore.toComposition outer_source_eq inner_source_rm_eq inner_subfield_eq
          inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq))
    (geometry :
      Section18Geometry
        (compositionCore.toComposition outer_source_eq inner_source_rm_eq inner_subfield_eq
          inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq))
    (geometry_composedDomain_eq : geometry.composedDomain = input.input.sourceDomain)
    (section9 :
      ∀ tupleD,
        Section18Section9
          (compositionCore.toComposition outer_source_eq inner_source_rm_eq inner_subfield_eq
            inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq) geometry tupleD) :
    Lemma95R2ProducerData family input where
  outerInput := outerInput
  outerOutput := outerOutput
  innerInput := innerInput
  innerRealization := innerRealization
  innerOutput := innerOutput
  outer_source_eq := outer_source_eq
  outer_subfieldCard_eq := outer_subfieldCard_eq
  outer_tupleArity_eq := outer_tupleArity_eq
  outer_tupleCount_eq := outer_tupleCount_eq
  outer_Delta_eq := outer_Delta_eq
  inner_Delta_eq := inner_Delta_eq
  inner_source_rm_eq := inner_source_rm_eq
  inner_subfield_eq := inner_subfield_eq
  inner_extensionDegree_eq := inner_extensionDegree_eq
  inner_tupleArity_eq := inner_tupleArity_eq
  inner_tupleCount_eq := inner_tupleCount_eq
  compositionCore := compositionCore
  composition :=
    compositionCore.toComposition outer_source_eq inner_source_rm_eq inner_subfield_eq
      inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq
  composition_eq := rfl
  composition_outer_eq := rfl
  composition_inner_eq := rfl
  composition_outerDiamond_eq := rfl
  rmHadDomainRealization := rmHadDomainRealization
  geometry := geometry
  geometry_composedDomain_eq := geometry_composedDomain_eq
  section9 := section9

/--
Build `Lemma95R2ProducerData` from the reduced §18 geometry core.

Unlike `ofCore`, this constructor does not take the faithful-domain nonempty/distance fields
or the composed-domain equality; those follow from `rmHadDomainRealization`.
-/
noncomputable def ofGeometryCore
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized
      family.toRightDegreeReductionProfile lemma93PolyQ)
    (outerInput :
      Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
        lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        outerInput.input)
    (innerInput : Lemma94InputProfiled family.toRightDegreeReductionProfile)
    (innerRealization : Lemma94InputProfiledFaithfulRMHadRealization innerInput)
    (innerOutput : Lemma94OutputProfiled family.toRightDegreeReductionProfile innerInput)
    (outer_source_eq : outerInput.input.source = input.input.source.rm)
    (outer_subfieldCard_eq : outerInput.input.subfieldCard = input.input.subfieldKCard)
    (outer_tupleArity_eq : outerInput.input.tupleArity = input.input.tupleArity)
    (outer_tupleCount_eq : outerInput.input.tupleCount = input.input.tupleCount)
    (outer_Delta_eq : outerInput.input.Delta = input.input.Delta)
    (inner_Delta_eq : innerInput.Delta = input.input.Delta)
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
        outerOutput.algorithm.target.fieldCard ^ (outerOutput.algorithm.target.dimension + 1))
    (compositionCore : Lemma95R2CompositionCoreData outerOutput innerOutput)
    (rmHadDomainRealization :
      Lemma95R2RMHadCodeDomainRealization input
        (compositionCore.toComposition outer_source_eq inner_source_rm_eq inner_subfield_eq
          inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq))
    (geometryCore : Lemma95R2Section18GeometryCore rmHadDomainRealization)
    (section9 :
      ∀ tupleD,
        Section18Section9
          (compositionCore.toComposition outer_source_eq inner_source_rm_eq inner_subfield_eq
            inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq)
          geometryCore.toSection18Geometry tupleD) :
    Lemma95R2ProducerData family input :=
  ofCore family input outerInput outerOutput innerInput innerRealization innerOutput
    outer_source_eq outer_subfieldCard_eq outer_tupleArity_eq outer_tupleCount_eq outer_Delta_eq
    inner_Delta_eq inner_source_rm_eq inner_subfield_eq inner_extensionDegree_eq
    inner_tupleArity_eq inner_tupleCount_eq compositionCore rmHadDomainRealization
    geometryCore.toSection18Geometry
    (by
      change rmHadDomainRealization.composedDomain = input.input.sourceDomain
      exact rmHadDomainRealization.composedDomain_eq_input)
    section9

/--
Build `Lemma95R2ProducerData` from the exact §9.3/§9.4 composition core and the
faithful RM-Hadamard domain realization.

The inner point-count identity is derived from the §9.4 basis data, the concrete §18
RM-Hadamard geometry is constructed from the Section 15/18 codeword theorems, and the
per-tuple `Section18Section9` proof is the concrete R2 theorem rather than a separately
supplied hypothesis.
-/
noncomputable def ofConcreteRMHadCodewords
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized
      family.toRightDegreeReductionProfile lemma93PolyQ)
    (outerInput :
      Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
        lemma93PolyQ)
    (outerOutput :
      Lemma93FinalRMRRConstructionOutput family.toRightDegreeReductionProfile lemma93PolyQ
        outerInput.input)
    (innerInput : Lemma94InputProfiled family.toRightDegreeReductionProfile)
    (innerRealization : Lemma94InputProfiledFaithfulRMHadRealization innerInput)
    (innerOutput : Lemma94OutputProfiled family.toRightDegreeReductionProfile innerInput)
    (outer_source_eq : outerInput.input.source = input.input.source.rm)
    (outer_subfieldCard_eq : outerInput.input.subfieldCard = input.input.subfieldKCard)
    (outer_tupleArity_eq : outerInput.input.tupleArity = input.input.tupleArity)
    (outer_tupleCount_eq : outerInput.input.tupleCount = input.input.tupleCount)
    (outer_Delta_eq : outerInput.input.Delta = input.input.Delta)
    (inner_Delta_eq : innerInput.Delta = input.input.Delta)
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
        outerOutput.algorithm.target.fieldCard ^ (outerOutput.algorithm.target.dimension + 1))
    (compositionCore : Lemma95R2CompositionCoreData outerOutput innerOutput)
    (rmHadDomainRealization :
      Lemma95R2RMHadCodeDomainRealization input
        (compositionCore.toComposition outer_source_eq inner_source_rm_eq inner_subfield_eq
          inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq)) :
    Lemma95R2ProducerData family input :=
  let hcard :
      Fintype.card
          (compositionCore.toComposition outer_source_eq inner_source_rm_eq inner_subfield_eq
            inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq).inner.sourceDomain.Point =
        (compositionCore.toComposition outer_source_eq inner_source_rm_eq inner_subfield_eq
          inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq).inner.tupleCount :=
    Lemma95R2Section18GeometryCore.composition_inner_sourceDomain_point_card_eq_tupleCount_of_core
        innerRealization
        compositionCore outer_source_eq inner_source_rm_eq inner_subfield_eq
        inner_extensionDegree_eq inner_tupleArity_eq inner_tupleCount_eq
  ofGeometryCore family input outerInput outerOutput innerInput innerRealization innerOutput
    outer_source_eq outer_subfieldCard_eq outer_tupleArity_eq outer_tupleCount_eq outer_Delta_eq
    inner_Delta_eq inner_source_rm_eq inner_subfield_eq inner_extensionDegree_eq
    inner_tupleArity_eq inner_tupleCount_eq compositionCore rmHadDomainRealization
    (Lemma95R2Section18GeometryCore.ofConcreteRMHadCodewords
      rmHadDomainRealization hcard)
    (Lemma95R2Section18GeometryCore.concreteR2Section9_of_rmHadCodewords
      rmHadDomainRealization hcard)

/-- Forget the §9.3/§9.4 construction outputs and retain the §18 R2 geometry datum
(`Lemma95R2Data`) used by the §9.5 assembly. -/
def toR2Data
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    Lemma95R2Data where
  composition := data.composition
  geometry := data.geometry
  section9 := data.section9

/-- The §9.4 inner source domain is the faithful RM-Hadamard code domain carried by Lemma 8.7. -/
theorem inner_sourceDomain_eq_code
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.sourceDomain = data.rmHadDomainRealization.innerCodeDomain := by
  let realization := data.rmHadDomainRealization
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  exact realization.inner_sourceDomain_eq_code

/-- The §9.4 inner source domain has the paper's BAD₂ pairwise-agreement bound. -/
theorem inner_sourceDomain_relativeDistance
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    (f g : data.composition.inner.sourceDomain.Decoded) (hfg : f ≠ g) :
    Probability.eventProb (fun p : data.composition.inner.sourceDomain.Point => f.1 p = g.1 p)
      ≤ data.rmHadDomainRealization.innerAgreementConstant := by
  let realization := data.rmHadDomainRealization
  let := realization.fieldF
  let := realization.fieldL
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  have hsrc :
      data.composition.inner.sourceDomain = realization.innerCodeDomain :=
    realization.inner_sourceDomain_eq_code
  let codeDom : FunctionDomain := realization.innerCodeDomain
  let fCode : codeDom.Decoded := FunctionDomain.decodedEquivOfEq hsrc f
  let gCode : codeDom.Decoded := FunctionDomain.decodedEquivOfEq hsrc g
  have hfgCode : fCode ≠ gCode := by
    intro h
    exact hfg ((FunctionDomain.decodedEquivOfEq hsrc).injective h)
  have hprob :
      Probability.eventProb (fun p : data.composition.inner.sourceDomain.Point => f.1 p = g.1 p) =
        Probability.eventProb (fun p : codeDom.Point => fCode.1 p = gCode.1 p) := by
    refine Probability.eventProb_equiv (FunctionDomain.pointEquivOfEq hsrc)
      (fun p : data.composition.inner.sourceDomain.Point => f.1 p = g.1 p)
      (fun p : codeDom.Point => fCode.1 p = gCode.1 p) ?_
    intro p
    dsimp [fCode, gCode, codeDom]
    rw [FunctionDomain.decodedEquivOfEq_apply, FunctionDomain.decodedEquivOfEq_apply]
    simp
  calc
    Probability.eventProb (fun p : data.composition.inner.sourceDomain.Point => f.1 p = g.1 p)
        = Probability.eventProb (fun p : codeDom.Point => fCode.1 p = gCode.1 p) := hprob
    _ ≤ realization.innerAgreementConstant :=
          realization.codeInnerDom_relativeDistance fCode gCode hfgCode

/-- The faithful §9.4 input source domain is the same code domain used by the R2 geometry. -/
theorem innerInput_sourceDomain_eq_innerCodeDomain
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.innerInput.sourceDomain = data.rmHadDomainRealization.innerCodeDomain := by
  calc
    data.innerInput.sourceDomain = data.innerOutput.algorithm.sourceDomain :=
      data.innerOutput.sourceDomain_eq.symm
    _ = data.composition.inner.sourceDomain := by
      rw [data.composition_inner_eq]
    _ = data.rmHadDomainRealization.innerCodeDomain :=
      data.rmHadDomainRealization.inner_sourceDomain_eq_code

/-- The faithful §9.4 input has one tuple slot for each point of its RM-Hadamard source
domain.

This is the cardinality computation behind the §18 random queried-point family: the
source points are `F^w × L^τ`, while the tuple count is `|F|^(w+1)`.  The equality
`|F| = |L|^τ` is not assumed; it is derived from the `L`-basis of `F` carried by the
faithful Lemma 9.4 realization. -/
theorem innerInput_sourceDomain_point_card_eq_tupleCount
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    Fintype.card data.innerInput.sourceDomain.Point = data.innerInput.tupleCount := by
  have hcomposition :
      Fintype.card data.composition.inner.sourceDomain.Point =
        data.composition.inner.tupleCount := by
    rw [data.composition_eq]
    exact
      Lemma95R2Section18GeometryCore.composition_inner_sourceDomain_point_card_eq_tupleCount_of_core
          data.innerRealization data.compositionCore data.outer_source_eq data.inner_source_rm_eq
          data.inner_subfield_eq data.inner_extensionDegree_eq data.inner_tupleArity_eq
          data.inner_tupleCount_eq
  rw [data.composition_inner_eq, data.innerOutput.sourceDomain_eq,
    data.innerOutput.tupleCount_eq] at hcomposition
  exact hcomposition

/-- The §18 composition inner source has exactly as many points as the inner tuple count. -/
theorem composition_inner_sourceDomain_point_card_eq_tupleCount
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    Fintype.card data.composition.inner.sourceDomain.Point =
      data.composition.inner.tupleCount := by
  rw [data.composition_inner_eq, data.innerOutput.sourceDomain_eq,
    data.innerOutput.tupleCount_eq]
  exact data.innerInput_sourceDomain_point_card_eq_tupleCount

/-- The canonical §18 random queried-point indexing: identify tuple slots with the
faithful inner RM-Hadamard source points. -/
noncomputable def compositionInnerRandomPointEquiv
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    Fin data.composition.inner.tupleCount ≃ data.composition.inner.sourceDomain.Point :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    exact (data.composition_inner_sourceDomain_point_card_eq_tupleCount).symm)

/-- The §18 random queried-point family over the realized inner source. -/
noncomputable def compositionInnerRandomPoint
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    Fin data.composition.inner.tupleCount → data.composition.inner.sourceDomain.Point :=
  data.compositionInnerRandomPointEquiv

/-- The canonical §18 random queried-point family is regular with multiplicity one. -/
theorem compositionInnerRandomPoint_regular
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    (p : data.composition.inner.sourceDomain.Point) :
    Fintype.card {i : Fin data.composition.inner.tupleCount //
      data.compositionInnerRandomPoint i = p} = 1 := by
  change Fintype.card {i : Fin data.composition.inner.tupleCount //
      data.compositionInnerRandomPointEquiv i = p} = 1
  exact ConcreteInnerRMHad.randomPoint_regular_of_equiv
    (data.compositionInnerRandomPointEquiv) p

/-- The canonical §18 random queried-point family has exactly the uniform source-point
marginal.

This is the probability form of `compositionInnerRandomPoint_regular`: because the
paper's tuple slots are identified bijectively with the faithful inner source points,
sampling a tuple index and then applying `randomPoint` is the same distribution as
sampling an inner source point directly. -/
theorem compositionInnerRandomPoint_eventProb_eq
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    (Q : data.composition.inner.sourceDomain.Point → Prop) [DecidablePred Q] :
    @Probability.eventProb (Fin data.composition.inner.tupleCount) inferInstance
        (fun i => Q (data.compositionInnerRandomPoint i)) =
      Probability.eventProb Q := by
  exact
    Probability.eventProb_equiv data.compositionInnerRandomPointEquiv
      (fun i => Q (data.compositionInnerRandomPoint i)) Q
      (fun _ => Iff.rfl)

/-- The BAD₂ agreement probability for the canonical §18 random queried-point family,
bounded by the faithful inner RM-Hadamard code distance constant. -/
theorem compositionInnerRandomPoint_innerAgreement_le
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    (f g : data.composition.inner.sourceDomain.Decoded) (hfg : f ≠ g) :
    @Probability.eventProb (Fin data.composition.inner.tupleCount) inferInstance
        (fun i =>
          f.1 (data.compositionInnerRandomPoint i) =
            g.1 (data.compositionInnerRandomPoint i))
      ≤ data.rmHadDomainRealization.innerAgreementConstant := by
  have hprob :
      @Probability.eventProb (Fin data.composition.inner.tupleCount) inferInstance
          (fun i =>
            f.1 (data.compositionInnerRandomPoint i) =
              g.1 (data.compositionInnerRandomPoint i)) =
        Probability.eventProb (fun p : data.composition.inner.sourceDomain.Point => f.1 p = g.1 p) :=
    data.compositionInnerRandomPoint_eventProb_eq
      (fun p : data.composition.inner.sourceDomain.Point => f.1 p = g.1 p)
  rw [hprob]
  exact data.inner_sourceDomain_relativeDistance f g hfg

/-- The §18 geometry's composed domain is the faithful §9.5 RM-Hadamard code domain. -/
theorem geometry_composedDomain_eq_code
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.geometry.composedDomain = data.rmHadDomainRealization.composedCodeDomain := by
  rw [data.geometry_composedDomain_eq,
    data.rmHadDomainRealization.input_sourceDomain_eq_code]

/-- The R2 inner-code BAD₂ constant is bounded by the displayed paper expression. -/
theorem rmHad_innerAgreementConstant_le
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.rmHadDomainRealization.innerAgreementConstant ≤
      (data.composition.inner.source.rm.decodingDegree : ℝ) /
          (data.composition.inner.source.rm.fieldCard : ℝ) +
        1 / (data.composition.inner.source.subfieldCard : ℝ) :=
  data.rmHadDomainRealization.innerCodeRelativeDistance_le

/-- The canonical §18 random queried-point BAD₂ bound in the displayed paper form
`d' / |F| + 1 / |L|`. -/
theorem compositionInnerRandomPoint_innerAgreement_le_paper
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    (f g : data.composition.inner.sourceDomain.Decoded) (hfg : f ≠ g) :
    @Probability.eventProb (Fin data.composition.inner.tupleCount) inferInstance
        (fun i =>
          f.1 (data.compositionInnerRandomPoint i) =
            g.1 (data.compositionInnerRandomPoint i))
      ≤ (data.composition.inner.source.rm.decodingDegree : ℝ) /
          (data.composition.inner.source.rm.fieldCard : ℝ) +
        1 / (data.composition.inner.source.subfieldCard : ℝ) := by
  exact
    (data.compositionInnerRandomPoint_innerAgreement_le f g hfg).trans
      data.rmHad_innerAgreementConstant_le

/-- The §9.3 outer output has the RM source associated with the §9.5 diamond source. -/
theorem outerOutput_source_eq_input_rm
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.outerOutput.algorithm.source = input.input.source.rm := by
  rw [data.outerOutput.source_eq, data.outer_source_eq]

/-- The §9.3 outer output keeps the §9.5 tuple arity. -/
theorem outerOutput_tupleArity_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.outerOutput.algorithm.tupleArity = input.input.tupleArity := by
  rw [data.outerOutput.tupleArity_eq, data.outer_tupleArity_eq]

/-- The §9.3 outer output keeps the §9.5 tuple count. -/
theorem outerOutput_tupleCount_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.outerOutput.algorithm.tupleCount = input.input.tupleCount := by
  rw [data.outerOutput.tupleCount_eq, data.outer_tupleCount_eq]

/-- The §9.3 outer target has the original RM field cardinality. -/
theorem outerOutput_target_fieldCard_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.outerOutput.algorithm.target.fieldCard = input.input.source.rm.fieldCard := by
  rw [data.outerOutput.target_fieldCard_eq, data.outer_source_eq]

/-- The §9.3 outer output used in §9.5 has composed depth `2`. -/
theorem outerOutput_depth_eq_two
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.outerOutput.algorithm.params.depth = 2 :=
  data.outerOutput.depth_eq

/-- The §9.3 outer output used in §9.5 has left degree `T(Delta)^4`. -/
theorem outerOutput_degLeft_eq_input_T_four
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.outerOutput.algorithm.params.degLeft =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) := by
  rw [data.outerOutput.degLeft_eq, data.outer_Delta_eq]

/-- The §9.3 outer output used in §9.5 has right degree `T(Delta)^2`. -/
theorem outerOutput_degRight_eq_input_T_sq
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.outerOutput.algorithm.params.degRight =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (2 : ℕ) := by
  rw [data.outerOutput.degRight_eq, data.outer_Delta_eq]

/-- The §18 composition's outer diamond is the §9.5 source, hence its RM part is the
source of the §9.3 outer invocation. -/
theorem composition_outerDiamond_rm_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.outerDiamond.rm = input.input.source.rm := by
  rw [data.composition_outerDiamond_eq]

/-- The §18 composition outer graph is over the original RM source. -/
theorem composition_outer_source_eq_input_rm
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.outer.source = input.input.source.rm := by
  rw [data.composition_outer_eq]
  exact data.outerOutput_source_eq_input_rm

/-- The §18 composition outer graph has the §9.5 tuple arity. -/
theorem composition_outer_tupleArity_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.outer.tupleArity = input.input.tupleArity := by
  rw [data.composition_outer_eq]
  exact data.outerOutput_tupleArity_eq_input

/-- The §18 composition outer graph has the §9.5 tuple count. -/
theorem composition_outer_tupleCount_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.outer.tupleCount = input.input.tupleCount := by
  rw [data.composition_outer_eq]
  exact data.outerOutput_tupleCount_eq_input

/-- The §18 composition outer target has the original RM field cardinality. -/
theorem composition_outer_target_fieldCard_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.outer.target.fieldCard = input.input.source.rm.fieldCard := by
  rw [data.composition_outer_eq]
  exact data.outerOutput_target_fieldCard_eq_input

/-- The §18 composition outer graph has the §9.5 outer depth `2`. -/
theorem composition_outer_depth_eq_two
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.outer.params.depth = 2 := by
  rw [data.composition_outer_eq]
  exact data.outerOutput_depth_eq_two

/-- The §18 composition outer graph has left degree `T(Delta)^4`. -/
theorem composition_outer_degLeft_eq_input_T_four
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.outer.params.degLeft =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) := by
  rw [data.composition_outer_eq]
  exact data.outerOutput_degLeft_eq_input_T_four

/-- The §18 composition outer graph has right degree `T(Delta)^2`. -/
theorem composition_outer_degRight_eq_input_T_sq
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.outer.params.degRight =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (2 : ℕ) := by
  rw [data.composition_outer_eq]
  exact data.outerOutput_degRight_eq_input_T_sq

/-- The §18 composition inner graph has right degree `T(Delta)`. -/
theorem composition_inner_degRight_eq_input_T
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.params.degRight =
      family.toRightDegreeReductionProfile.T input.input.Delta := by
  rw [data.composition_inner_eq, data.innerOutput.degRight_eq_T, data.inner_Delta_eq]

/-- The right degree of the §18-composed algorithm is bounded by the §9.5 product `T(Delta)^3`. -/
theorem composed_degRight_le_input_T_cube
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ((data.toR2Data.composed.algorithm.params.degRight : ℕ) : ℝ) ≤
      ((family.toRightDegreeReductionProfile.T input.input.Delta ^ (3 : ℕ) : ℕ) : ℝ) := by
  have hle : data.toR2Data.composed.algorithm.params.degRight ≤
      data.composition.outer.params.degRight * data.composition.inner.params.degRight :=
    data.toR2Data.composed.degRight_le
  have hpow :
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (2 : ℕ) *
          family.toRightDegreeReductionProfile.T input.input.Delta =
        family.toRightDegreeReductionProfile.T input.input.Delta ^ (3 : ℕ) := by
    ring
  calc
    ((data.toR2Data.composed.algorithm.params.degRight : ℕ) : ℝ)
        ≤ ((data.composition.outer.params.degRight *
            data.composition.inner.params.degRight : ℕ) : ℝ) := by
          exact_mod_cast hle
    _ = ((family.toRightDegreeReductionProfile.T input.input.Delta ^ (2 : ℕ) *
            family.toRightDegreeReductionProfile.T input.input.Delta : ℕ) : ℝ) := by
          rw [data.composition_outer_degRight_eq_input_T_sq,
            data.composition_inner_degRight_eq_input_T]
    _ = ((family.toRightDegreeReductionProfile.T input.input.Delta ^ (3 : ℕ) : ℕ) : ℝ) := by
          rw [hpow]

/--
The A-side alphabet of the §18-composed algorithm is the paper's function space
`Ω_out → Σ_A,in`. Combining the finite §18 counting lemma with the transported
Lemma 9.4 RM-Hadamard left-alphabet invariant gives the concrete
`degleft_out * block_in * 2 log |L|` bound used in Theorem 14.
-/
theorem composed_leftAlphabet_logNatSize_le
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    (tupleD : Fin data.composition.outer.tupleCount → Fin data.composition.outer.tupleArity →
      data.geometry.composedDomain.Point) :
    PCP.logNatSize
        (@Fintype.card
          (data.toR2Data.composed.algorithm.instanceOf tupleD).SigmaA.Decoded inferInstance) ≤
      (data.composition.outer.params.degLeft : ℝ) *
        (data.composition.inner.params.block : ℝ) *
          (2 * PCP.logNatSize input.input.source.subfieldCard) := by
  have hscale :
      0 ≤ 2 * PCP.logNatSize input.input.source.subfieldCard := by
    exact mul_nonneg (by norm_num) (le_of_lt (logNatSize_pos _))
  have hinner :
      PCP.logNatSize
          (@Fintype.card data.composition.inner.uniformStructure.SigmaA.Decoded inferInstance) ≤
        (data.composition.inner.params.block : ℝ) *
          (2 * PCP.logNatSize input.input.source.subfieldCard) := by
    rw [data.composition_inner_eq]
    simpa [data.inner_subfield_eq] using data.innerOutput.leftAlphabet_logNatSize_le
  have h18 := section18ComposedSigmaA_logNatSize_le data.composition
    (2 * PCP.logNatSize input.input.source.subfieldCard) hscale hinner
  rw [Set.fintypeCard_eq_ncard] at h18
  rw [Set.fintypeCard_eq_ncard]
  change PCP.logNatSize (section18ComposedSigmaA data.composition).decoded.ncard ≤
    (data.composition.outer.params.degLeft : ℝ) *
      (data.composition.inner.params.block : ℝ) *
        (2 * PCP.logNatSize input.input.source.subfieldCard)
  exact h18

/--
The paper's §18 left-alphabet block factor is bounded by `T(Delta)^8 * k`, the form used in
Theorem 14. This uses the exact outer left degree `T(Delta)^4`
and the transported Section 11 fact `block_in ≤ 2 * tupleArity_in`, with
`tupleArity_in = T(Delta)^4 * k + 3`.
-/
theorem composed_leftAlphabet_factor_le_T_eight
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    (data.composition.outer.params.degLeft : ℝ) *
        (data.composition.inner.params.block : ℝ) ≤
      8 *
        ((family.toRightDegreeReductionProfile.T input.input.Delta ^ (8 : ℕ) : ℕ) : ℝ) *
          (input.input.tupleArity : ℝ) := by
  let T : ℕ := family.toRightDegreeReductionProfile.T input.input.Delta
  let k : ℕ := input.input.tupleArity
  have hblockNat :
      data.composition.inner.params.block ≤ 2 * (T ^ (4 : ℕ) * k + 2 + 1) := by
    rw [data.composition_inner_eq]
    rw [show T ^ (4 : ℕ) * k + 2 + 1 = data.innerInput.tupleArity by
      dsimp [T, k]
      rw [data.inner_tupleArity_eq, data.outerOutput_degLeft_eq_input_T_four,
        data.outerOutput_tupleArity_eq_input, data.outerOutput_depth_eq_two]
      rfl]
    exact data.innerOutput.block_le_two_tupleArity
  have hTk_pos : 1 ≤ T ^ (4 : ℕ) * k := by
    have hTpos : 1 ≤ T := by
      dsimp [T]
      exact family.toRightDegreeReductionProfile.T_pos input.input.Delta
    have hk : 1 ≤ k := by
      dsimp [k]
      exact input.input.one_le_tupleArity
    exact Nat.mul_pos (pow_pos (lt_of_lt_of_le Nat.zero_lt_one hTpos) _) hk
  have hblockSmallNat :
      data.composition.inner.params.block ≤ 8 * (T ^ (4 : ℕ) * k) := by
    calc
      data.composition.inner.params.block ≤ 2 * (T ^ (4 : ℕ) * k + 2 + 1) :=
        hblockNat
      _ ≤ 2 * (4 * (T ^ (4 : ℕ) * k)) := by
          apply Nat.mul_le_mul_left
          omega
      _ = 8 * (T ^ (4 : ℕ) * k) := by ring
  have hblockSmall :
      (data.composition.inner.params.block : ℝ) ≤
        8 * ((T ^ (4 : ℕ) : ℕ) : ℝ) * (k : ℝ) := by
    calc
      (data.composition.inner.params.block : ℝ)
          ≤ ((8 * (T ^ (4 : ℕ) * k) : ℕ) : ℝ) := by
            exact_mod_cast hblockSmallNat
      _ = 8 * ((T ^ (4 : ℕ) : ℕ) : ℝ) * (k : ℝ) := by
            norm_num [Nat.cast_mul, Nat.cast_pow]
            ring
  have houter :
      data.composition.outer.params.degLeft = T ^ (4 : ℕ) := by
    dsimp [T]
    exact data.composition_outer_degLeft_eq_input_T_four
  rw [houter]
  calc
    ((T ^ (4 : ℕ) : ℕ) : ℝ) * (data.composition.inner.params.block : ℝ)
        ≤ ((T ^ (4 : ℕ) : ℕ) : ℝ) *
            (8 * ((T ^ (4 : ℕ) : ℕ) : ℝ) * (k : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hblockSmall (by positivity)
    _ = 8 * ((T ^ (8 : ℕ) : ℕ) : ℝ) * (k : ℝ) := by
          norm_num [Nat.cast_pow]
          ring

/--
Concrete §9.5/§18 left-degree product bound used by Theorem 14.

The outer §9.3 left degree is exactly `T(Delta)^4`; the transported exact §9.4
inner invariant gives `degLeft_in ≤ T(Delta) * |L|^(k' + 2)` for
`k' = T(Delta)^4 * k + 3`.  The §18 product degree is therefore bounded by
`T(Delta)^5 * |L|^(T(Delta)^4 * k + 5)`.
-/
theorem composed_degLeft_le_T_five_mul_subfield_pow
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ((data.toR2Data.composed.algorithm.params.degLeft : ℕ) : ℝ) ≤
      ((family.toRightDegreeReductionProfile.T input.input.Delta ^ (5 : ℕ) : ℕ) : ℝ) *
        Real.rpow (input.input.source.subfieldCard : ℝ)
          ((((family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
                input.input.tupleArity + 2 + 1 : ℕ) : ℝ) + 2)) := by
  let T : ℕ := family.toRightDegreeReductionProfile.T input.input.Delta
  let k : ℕ := input.input.tupleArity
  let L : ℕ := input.input.source.subfieldCard
  have hinner :
      ((data.composition.inner.params.degLeft : ℕ) : ℝ) ≤
        (T : ℝ) *
          Real.rpow (L : ℝ) ((((T ^ (4 : ℕ) * k + 2 + 1 : ℕ) : ℝ) + 2)) := by
    rw [data.composition_inner_eq]
    have htuple :
        data.innerInput.tupleArity = T ^ (4 : ℕ) * k + 2 + 1 := by
      dsimp [T, k]
      rw [data.inner_tupleArity_eq, data.outerOutput_degLeft_eq_input_T_four,
        data.outerOutput_tupleArity_eq_input, data.outerOutput_depth_eq_two]
      simp [BipartiteExpanderFamily.toRightDegreeReductionProfile_T]
    have hbound := data.innerOutput.degLeft_le_T_mul_subfield_pow_add_two
    rw [data.inner_Delta_eq, data.inner_subfield_eq, htuple] at hbound
    simpa [T, L] using hbound
  have houter :
      data.composition.outer.params.degLeft = T ^ (4 : ℕ) := by
    dsimp [T]
    exact data.composition_outer_degLeft_eq_input_T_four
  calc
    ((data.toR2Data.composed.algorithm.params.degLeft : ℕ) : ℝ)
        ≤ ((data.composition.outer.params.degLeft *
            data.composition.inner.params.degLeft : ℕ) : ℝ) := by
          exact_mod_cast data.toR2Data.composed.degLeft_le
    _ = (data.composition.outer.params.degLeft : ℝ) *
          (data.composition.inner.params.degLeft : ℝ) := by
          norm_num [Nat.cast_mul]
    _ = ((T ^ (4 : ℕ) : ℕ) : ℝ) *
          (data.composition.inner.params.degLeft : ℝ) := by
          rw [houter]
    _ ≤ ((T ^ (4 : ℕ) : ℕ) : ℝ) *
          ((T : ℝ) *
            Real.rpow (L : ℝ) ((((T ^ (4 : ℕ) * k + 2 + 1 : ℕ) : ℝ) + 2))) := by
          exact mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = ((T ^ (5 : ℕ) : ℕ) : ℝ) *
          Real.rpow (L : ℝ) ((((T ^ (4 : ℕ) * k + 2 + 1 : ℕ) : ℝ) + 2)) := by
          norm_num [Nat.cast_pow]
          ring

/-- The §9.4 inner construction is invoked with the Lemma 9.5 right-degree parameter `Delta`. -/
theorem innerInput_Delta_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.innerInput.Delta = input.input.Delta :=
  data.inner_Delta_eq

/--
The §9.4 inner `δ_min` bound, transported through the §9.5/§18 alignment, is one
of the final §9.5 RM-Had `δ_min` witness components.
-/
def innerDeltaMinFinalWitness
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    FinalRMHadDeltaBoundWitness data.composition.inner.quality.deltaMin
      input.input.source.subfieldCard input.input.source.rm.decodingDegree
      input.input.tupleArity input.input.Delta input.input.source.rm.fieldCard
      input.input.subfieldKCard input.input.source.rm.dimension := by
  have h :=
    finalRMHadDeltaBound_of_inner
      (deltaMin := data.innerOutput.algorithm.quality.deltaMin)
      (subfieldL := data.innerInput.source.subfieldCard)
      (decodingDegree := input.input.source.rm.decodingDegree)
      (tupleArity := input.input.tupleArity)
      (Delta := data.innerInput.Delta)
      (fieldCard := input.input.source.rm.fieldCard)
      (subfieldK := input.input.subfieldKCard)
      (dimension := input.input.source.rm.dimension)
      data.innerOutput.deltaMin_bound
  simpa [data.composition_inner_eq, data.inner_subfield_eq, data.innerInput_Delta_eq_input] using h

/-- The raw §18 inner term `δ_min,in^c` is a final §9.5 witness component. -/
def innerDeltaMinRpowFinalWitness
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow data.composition.inner.quality.deltaMin
        (lemma181ExplicitExponent data.composition.toLemma181Input))
      input.input.source.subfieldCard input.input.source.rm.decodingDegree
      input.input.tupleArity input.input.Delta input.input.source.rm.fieldCard
      input.input.subfieldKCard input.input.source.rm.dimension := by
  have h :=
    finalRMHadDeltaBound_of_inner_scaledRpow
      (deltaMin := data.innerOutput.algorithm.quality.deltaMin)
      (scale := 1)
      (c := lemma181ExplicitExponent data.composition.toLemma181Input)
      (subfieldL := data.innerInput.source.subfieldCard)
      (decodingDegree := input.input.source.rm.decodingDegree)
      (tupleArity := input.input.tupleArity)
      (Delta := data.innerInput.Delta)
      (fieldCard := input.input.source.rm.fieldCard)
      (subfieldK := input.input.subfieldKCard)
      (dimension := input.input.source.rm.dimension)
      data.innerOutput.deltaMin_bound
      (le_of_lt data.innerOutput.algorithm.quality.deltaMin_pos)
      (by norm_num)
      (lemma181ExplicitExponent_pos data.composition.toLemma181Input)
  -- Set the exponent fields directly from `h` (so they reduce by `rfl`); only `bound`
  -- carries the index-alignment `simpa` cast.
  refine
    { constant := h.constant
      subfieldLExponent := h.subfieldLExponent
      fieldExponent := h.fieldExponent
      subfieldKExponent := h.subfieldKExponent
      deltaExponent := h.deltaExponent
      dimensionExponentF := h.dimensionExponentF
      dimensionExponentK := h.dimensionExponentK
      constant_pos := h.constant_pos
      subfieldLExponent_pos := h.subfieldLExponent_pos
      fieldExponent_pos := h.fieldExponent_pos
      subfieldKExponent_pos := h.subfieldKExponent_pos
      deltaExponent_pos := h.deltaExponent_pos
      dimensionExponentF_nonneg := h.dimensionExponentF_nonneg
      dimensionExponentK_nonneg := h.dimensionExponentK_nonneg
      bound := ?_ }
  simpa [data.composition_inner_eq, data.inner_subfield_eq, data.innerInput_Delta_eq_input]
    using h.bound

/--
The §18 inner-threshold term `(δ_min,in · (c_in + 2))^c` is a final §9.5
witness component, with the list-polynomial constant absorbed into the witness
constant.
-/
def innerSmallFinalWitness
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow
        (data.composition.inner.quality.deltaMin *
          (data.composition.toLemma181Input.inner_list_polynomial.constant + 2))
        (lemma181ExplicitExponent data.composition.toLemma181Input))
      input.input.source.subfieldCard input.input.source.rm.decodingDegree
      input.input.tupleArity input.input.Delta input.input.source.rm.fieldCard
      input.input.subfieldKCard input.input.source.rm.dimension := by
  have hscale :
      0 < data.composition.toLemma181Input.inner_list_polynomial.constant + 2 := by
    linarith [data.composition.toLemma181Input.inner_list_polynomial.constant_pos]
  have h :=
    finalRMHadDeltaBound_of_inner_scaledRpow
      (deltaMin := data.innerOutput.algorithm.quality.deltaMin)
      (scale := data.composition.toLemma181Input.inner_list_polynomial.constant + 2)
      (c := lemma181ExplicitExponent data.composition.toLemma181Input)
      (subfieldL := data.innerInput.source.subfieldCard)
      (decodingDegree := input.input.source.rm.decodingDegree)
      (tupleArity := input.input.tupleArity)
      (Delta := data.innerInput.Delta)
      (fieldCard := input.input.source.rm.fieldCard)
      (subfieldK := input.input.subfieldKCard)
      (dimension := input.input.source.rm.dimension)
      data.innerOutput.deltaMin_bound
      (le_of_lt data.innerOutput.algorithm.quality.deltaMin_pos)
      hscale
      (lemma181ExplicitExponent_pos data.composition.toLemma181Input)
  refine
    { constant := h.constant
      subfieldLExponent := h.subfieldLExponent
      fieldExponent := h.fieldExponent
      subfieldKExponent := h.subfieldKExponent
      deltaExponent := h.deltaExponent
      dimensionExponentF := h.dimensionExponentF
      dimensionExponentK := h.dimensionExponentK
      constant_pos := h.constant_pos
      subfieldLExponent_pos := h.subfieldLExponent_pos
      fieldExponent_pos := h.fieldExponent_pos
      subfieldKExponent_pos := h.subfieldKExponent_pos
      deltaExponent_pos := h.deltaExponent_pos
      dimensionExponentF_nonneg := h.dimensionExponentF_nonneg
      dimensionExponentK_nonneg := h.dimensionExponentK_nonneg
      bound := ?_ }
  simpa [data.composition_inner_eq, data.inner_subfield_eq, data.innerInput_Delta_eq_input,
    mul_comm, mul_left_comm, mul_assoc] using h.bound

/-- The direct §18 outer-diamond subfield term is the final §9.5 `L`-term witness. -/
def outerDiamondSubfieldFinalWitness
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow ((1 : ℝ) / (data.composition.outerDiamond.subfieldCard : ℝ))
        (lemma181ExplicitExponent data.composition.toLemma181Input))
      input.input.source.subfieldCard input.input.source.rm.decodingDegree
      input.input.tupleArity input.input.Delta input.input.source.rm.fieldCard
      input.input.subfieldKCard input.input.source.rm.dimension := by
  have h :=
    finalRMHadDeltaBound_of_subfieldLTerm
      (subfieldL := input.input.source.subfieldCard)
      (decodingDegree := input.input.source.rm.decodingDegree)
      (tupleArity := input.input.tupleArity)
      (Delta := input.input.Delta)
      (fieldCard := input.input.source.rm.fieldCard)
      (subfieldK := input.input.subfieldKCard)
      (dimension := input.input.source.rm.dimension)
      (c := lemma181ExplicitExponent data.composition.toLemma181Input)
      (lemma181ExplicitExponent_pos data.composition.toLemma181Input)
  refine
    { constant := h.constant
      subfieldLExponent := h.subfieldLExponent
      fieldExponent := h.fieldExponent
      subfieldKExponent := h.subfieldKExponent
      deltaExponent := h.deltaExponent
      dimensionExponentF := h.dimensionExponentF
      dimensionExponentK := h.dimensionExponentK
      constant_pos := h.constant_pos
      subfieldLExponent_pos := h.subfieldLExponent_pos
      fieldExponent_pos := h.fieldExponent_pos
      subfieldKExponent_pos := h.subfieldKExponent_pos
      deltaExponent_pos := h.deltaExponent_pos
      dimensionExponentF_nonneg := h.dimensionExponentF_nonneg
      dimensionExponentK_nonneg := h.dimensionExponentK_nonneg
      bound := ?_ }
  simpa [data.composition_outerDiamond_eq] using h.bound

/-- The direct §18 outer-source degree term is a final §9.5 field-term witness. -/
def outerSourceDegreeFinalWitness
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow
        ((data.composition.outer.source.decodingDegree : ℝ) /
          (data.composition.outer.source.fieldCard : ℝ))
        (lemma181ExplicitExponent data.composition.toLemma181Input))
      input.input.source.subfieldCard input.input.source.rm.decodingDegree
      input.input.tupleArity input.input.Delta input.input.source.rm.fieldCard
      input.input.subfieldKCard input.input.source.rm.dimension := by
  have hfield : 0 < (input.input.source.rm.fieldCard : ℝ) := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one input.input.source.rm.one_lt_fieldCard
  have h :=
    finalRMHadDeltaBound_of_outerDegreeTerm
      (subfieldL := input.input.source.subfieldCard)
      (decodingDegree := input.input.source.rm.decodingDegree)
      (tupleArity := input.input.tupleArity)
      (Delta := input.input.Delta)
      (fieldCard := input.input.source.rm.fieldCard)
      (subfieldK := input.input.subfieldKCard)
      (dimension := input.input.source.rm.dimension)
      (c := lemma181ExplicitExponent data.composition.toLemma181Input)
      (lemma181ExplicitExponent_pos data.composition.toLemma181Input)
      hfield input.input.one_le_tupleArity input.input.Delta_pos
  refine
    { constant := h.constant
      subfieldLExponent := h.subfieldLExponent
      fieldExponent := h.fieldExponent
      subfieldKExponent := h.subfieldKExponent
      deltaExponent := h.deltaExponent
      dimensionExponentF := h.dimensionExponentF
      dimensionExponentK := h.dimensionExponentK
      constant_pos := h.constant_pos
      subfieldLExponent_pos := h.subfieldLExponent_pos
      fieldExponent_pos := h.fieldExponent_pos
      subfieldKExponent_pos := h.subfieldKExponent_pos
      deltaExponent_pos := h.deltaExponent_pos
      dimensionExponentF_nonneg := h.dimensionExponentF_nonneg
      dimensionExponentK_nonneg := h.dimensionExponentK_nonneg
      bound := ?_ }
  simpa [data.composition_outer_source_eq_input_rm] using h.bound

/--
The first §18 `codeSmall` term for the §9.5 composition, assuming the paper's numeric
alignment on decoding degrees:
`d'_inner ≤ d' · k · Delta`.

This isolates the analytic absorption, taking the natural-number inequality as a hypothesis;
`innerCodeSmallFinalWitness_fromLemma93TargetBound` discharges it from the §9.3
target-decoding-degree bound.
-/
def innerCodeSmallFinalWitness_of_decodingDegree_le
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    (hdecode :
      data.composition.inner.source.rm.decodingDegree ≤
        input.input.source.rm.decodingDegree * input.input.tupleArity * input.input.Delta) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow
        ((((data.composition.inner.source.rm.decodingDegree : ℝ) /
              (input.input.source.rm.fieldCard : ℝ)) +
            (1 : ℝ) / (input.input.source.subfieldCard : ℝ)) *
          ((data.composition.inner_list_polynomial.constant + 2) *
            (data.composition.inner_list_polynomial.constant *
              Real.rpow (data.composition.inner_list_polynomial.constant + 2)
                data.composition.inner_list_polynomial.exponent)))
        (lemma181ExplicitExponent data.composition.toLemma181Input))
      input.input.source.subfieldCard input.input.source.rm.decodingDegree
      input.input.tupleArity input.input.Delta input.input.source.rm.fieldCard
      input.input.subfieldKCard input.input.source.rm.dimension := by
  have hscale :
      0 <
        (data.composition.inner_list_polynomial.constant + 2) *
          (data.composition.inner_list_polynomial.constant *
            Real.rpow (data.composition.inner_list_polynomial.constant + 2)
              data.composition.inner_list_polynomial.exponent) := by
    have hc2 : 0 < data.composition.inner_list_polynomial.constant + 2 := by
      linarith [data.composition.inner_list_polynomial.constant_pos]
    have hpow :
        0 < Real.rpow (data.composition.inner_list_polynomial.constant + 2)
          data.composition.inner_list_polynomial.exponent :=
      Real.rpow_pos_of_pos hc2 _
    exact mul_pos hc2 (mul_pos data.composition.inner_list_polynomial.constant_pos hpow)
  have hsubfieldL : 0 < (input.input.source.subfieldCard : ℝ) := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one input.input.source.one_lt_subfieldCard
  have hfield : 0 < (input.input.source.rm.fieldCard : ℝ) := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one input.input.source.rm.one_lt_fieldCard
  have hfieldRatio :
      (data.composition.inner.source.rm.decodingDegree : ℝ) /
          (input.input.source.rm.fieldCard : ℝ) ≤
        ((input.input.source.rm.decodingDegree * input.input.tupleArity *
            input.input.Delta : ℕ) : ℝ) / (input.input.source.rm.fieldCard : ℝ) := by
    have hnum :
        (data.composition.inner.source.rm.decodingDegree : ℝ) ≤
          ((input.input.source.rm.decodingDegree * input.input.tupleArity *
            input.input.Delta : ℕ) : ℝ) := by
      exact_mod_cast hdecode
    exact div_le_div_of_nonneg_right hnum (le_of_lt hfield)
  exact
    finalRMHadDeltaBound_of_codeSmallTerm
      (subfieldL := input.input.source.subfieldCard)
      (innerDecodingDegree := data.composition.inner.source.rm.decodingDegree)
      (decodingDegree := input.input.source.rm.decodingDegree)
      (tupleArity := input.input.tupleArity)
      (Delta := input.input.Delta)
      (fieldCard := input.input.source.rm.fieldCard)
      (subfieldK := input.input.subfieldKCard)
      (dimension := input.input.source.rm.dimension)
      (scale :=
        (data.composition.inner_list_polynomial.constant + 2) *
          (data.composition.inner_list_polynomial.constant *
            Real.rpow (data.composition.inner_list_polynomial.constant + 2)
              data.composition.inner_list_polynomial.exponent))
      (c := lemma181ExplicitExponent data.composition.toLemma181Input)
      hscale
      (lemma181ExplicitExponent_pos data.composition.toLemma181Input)
      hsubfieldL hfield hfieldRatio

/-- The §18 composition inner RM source is the §9.3 outer target `D₁`. -/
theorem composition_inner_source_rm_eq_outerTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.source.rm = data.outerOutput.algorithm.target := by
  rw [data.composition_inner_eq]
  rw [data.innerOutput.source_eq]
  exact data.inner_source_rm_eq

/-- The §9.3 outer output target decoding degree is no larger than the original RM
decoding degree used by Lemma 9.5. -/
theorem outerOutput_target_decodingDegree_le_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.outerOutput.algorithm.target.decodingDegree ≤
      input.input.source.rm.decodingDegree := by
  simpa [data.outer_source_eq] using data.outerOutput.target_decodingDegree_le

/-- The §18 inner RM source is the §9.3 target, hence its decoding degree is bounded by the
original RM decoding degree. -/
theorem composition_inner_source_rm_decodingDegree_le_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.source.rm.decodingDegree ≤
      input.input.source.rm.decodingDegree := by
  calc
    data.composition.inner.source.rm.decodingDegree =
        data.outerOutput.algorithm.target.decodingDegree := by
          rw [data.composition_inner_source_rm_eq_outerTarget]
    _ ≤ input.input.source.rm.decodingDegree :=
        data.outerOutput_target_decodingDegree_le_input

/-- The natural-number alignment needed by the §18 code-small term:
`d'_in ≤ d' · k · Delta`.  The Lemma 9.3 target-decoding invariant gives
`d'_in ≤ d'`, and the paper hypotheses give `1 ≤ k` and `0 < Delta`. -/
theorem composition_inner_source_rm_decodingDegree_le_finalFieldNumerator
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.source.rm.decodingDegree ≤
      input.input.source.rm.decodingDegree * input.input.tupleArity * input.input.Delta := by
  have hfactor_pos : 0 < input.input.tupleArity * input.input.Delta := by
    exact Nat.mul_pos
      (Nat.lt_of_lt_of_le Nat.zero_lt_one input.input.one_le_tupleArity)
      input.input.Delta_pos
  have hmul :
      input.input.source.rm.decodingDegree ≤
        input.input.source.rm.decodingDegree *
          (input.input.tupleArity * input.input.Delta) :=
    Nat.le_mul_of_pos_right _ hfactor_pos
  calc
    data.composition.inner.source.rm.decodingDegree
        ≤ input.input.source.rm.decodingDegree :=
          data.composition_inner_source_rm_decodingDegree_le_input
    _ ≤ input.input.source.rm.decodingDegree *
          (input.input.tupleArity * input.input.Delta) := hmul
    _ = input.input.source.rm.decodingDegree * input.input.tupleArity * input.input.Delta := by
          rw [Nat.mul_assoc]

/-- The §18 composition inner RM source has the original RM field cardinality. -/
theorem composition_inner_source_rm_fieldCard_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.source.rm.fieldCard = input.input.source.rm.fieldCard := by
  calc
    data.composition.inner.source.rm.fieldCard = data.outerOutput.algorithm.target.fieldCard := by
      rw [data.composition_inner_source_rm_eq_outerTarget]
    _ = input.input.source.rm.fieldCard := data.outerOutput_target_fieldCard_eq_input

/-- The §18 composition preserves the Hadamard subfield cardinality from the §9.5 source. -/
theorem composition_inner_subfield_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.source.subfieldCard = input.input.source.subfieldCard := by
  rw [data.composition_inner_eq]
  rw [data.innerOutput.source_eq]
  exact data.inner_subfield_eq

/--
Exact `toLemma181Input` form of the §18 code-small term witness, after the field
and subfield cardinalities of the inner RM-Had source have been aligned to the §9.5
input.
-/
def innerCodeSmallFinalWitness
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    (hdecode :
      data.composition.inner.source.rm.decodingDegree ≤
        input.input.source.rm.decodingDegree * input.input.tupleArity * input.input.Delta) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow
        ((((data.composition.toLemma181Input.inner.source.rm.decodingDegree : ℝ) /
              (data.composition.toLemma181Input.inner.source.rm.fieldCard : ℝ)) +
            (1 : ℝ) / (data.composition.toLemma181Input.inner.source.subfieldCard : ℝ)) *
          ((data.composition.toLemma181Input.inner_list_polynomial.constant + 2) *
            (data.composition.toLemma181Input.inner_list_polynomial.constant *
              Real.rpow (data.composition.toLemma181Input.inner_list_polynomial.constant + 2)
                data.composition.toLemma181Input.inner_list_polynomial.exponent)))
        (lemma181ExplicitExponent data.composition.toLemma181Input))
      input.input.source.subfieldCard input.input.source.rm.decodingDegree
      input.input.tupleArity input.input.Delta input.input.source.rm.fieldCard
      input.input.subfieldKCard input.input.source.rm.dimension := by
  have h := data.innerCodeSmallFinalWitness_of_decodingDegree_le hdecode
  refine
    { constant := h.constant
      subfieldLExponent := h.subfieldLExponent
      fieldExponent := h.fieldExponent
      subfieldKExponent := h.subfieldKExponent
      deltaExponent := h.deltaExponent
      dimensionExponentF := h.dimensionExponentF
      dimensionExponentK := h.dimensionExponentK
      constant_pos := h.constant_pos
      subfieldLExponent_pos := h.subfieldLExponent_pos
      fieldExponent_pos := h.fieldExponent_pos
      subfieldKExponent_pos := h.subfieldKExponent_pos
      deltaExponent_pos := h.deltaExponent_pos
      dimensionExponentF_nonneg := h.dimensionExponentF_nonneg
      dimensionExponentK_nonneg := h.dimensionExponentK_nonneg
      bound := ?_ }
  simpa [Section18CompositionInput.toLemma181Input,
    data.composition_inner_source_rm_fieldCard_eq_input,
    data.composition_inner_subfield_eq_input] using h.bound

/-- The first §18 code-small term for `Lemma95R2ProducerData`, with the decoding-degree
premise discharged from the Lemma 9.3 target-decoding invariant. -/
def innerCodeSmallFinalWitness_fromLemma93TargetBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow
        ((((data.composition.toLemma181Input.inner.source.rm.decodingDegree : ℝ) /
              (data.composition.toLemma181Input.inner.source.rm.fieldCard : ℝ)) +
            (1 : ℝ) / (data.composition.toLemma181Input.inner.source.subfieldCard : ℝ)) *
          ((data.composition.toLemma181Input.inner_list_polynomial.constant + 2) *
            (data.composition.toLemma181Input.inner_list_polynomial.constant *
              Real.rpow (data.composition.toLemma181Input.inner_list_polynomial.constant + 2)
                data.composition.toLemma181Input.inner_list_polynomial.exponent)))
        (lemma181ExplicitExponent data.composition.toLemma181Input))
      input.input.source.subfieldCard input.input.source.rm.decodingDegree
      input.input.tupleArity input.input.Delta input.input.source.rm.fieldCard
      input.input.subfieldKCard input.input.source.rm.dimension :=
  data.innerCodeSmallFinalWitness
    data.composition_inner_source_rm_decodingDegree_le_finalFieldNumerator

/-- The raw §18 outer term `δ_min,out^c`, transported from the Lemma 9.3
final RM-RR `δ_min` witness, is a final §9.5 RM-Had witness component. -/
def outerDeltaMinRpowFinalWitness
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow data.composition.outer.quality.deltaMin
        (lemma181ExplicitExponent data.composition.toLemma181Input))
      input.input.source.subfieldCard input.input.source.rm.decodingDegree
      input.input.tupleArity input.input.Delta input.input.source.rm.fieldCard
      input.input.subfieldKCard input.input.source.rm.dimension := by
  have hfield : 0 < (data.outerInput.input.source.fieldCard : ℝ) := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one data.outerInput.input.source.one_lt_fieldCard
  have hdimension : 1 ≤ data.outerInput.input.source.dimension := by
    exact Nat.succ_le_of_lt
      (Nat.lt_trans (by norm_num : 0 < 4) data.outerInput.input.dimension_gt_four)
  have h :=
    finalRMHadDeltaBound_of_finalRMRR_scaledRpow
      (deltaMin := data.outerOutput.algorithm.quality.deltaMin)
      (scale := 1)
      (c := lemma181ExplicitExponent data.composition.toLemma181Input)
      (subfieldL := input.input.source.subfieldCard)
      (decodingDegree := data.outerInput.input.source.decodingDegree)
      (tupleArity := data.outerInput.input.tupleArity)
      (Delta := data.outerInput.input.Delta)
      (fieldCard := data.outerInput.input.source.fieldCard)
      (subfieldK := data.outerInput.input.subfieldCard)
      (dimension := data.outerInput.input.source.dimension)
      data.outerOutput.deltaMin_bound
      (le_of_lt data.outerOutput.algorithm.quality.deltaMin_pos)
      (by simpa using data.outerOutput.algorithm.quality.deltaMin_lt_one)
      (by norm_num)
      (lemma181ExplicitExponent_pos data.composition.toLemma181Input)
      hfield data.outerInput.input.one_le_tupleArity data.outerInput.input.Delta_pos
      hdimension
  refine
    { constant := h.constant
      subfieldLExponent := h.subfieldLExponent
      fieldExponent := h.fieldExponent
      subfieldKExponent := h.subfieldKExponent
      deltaExponent := h.deltaExponent
      dimensionExponentF := h.dimensionExponentF
      dimensionExponentK := h.dimensionExponentK
      constant_pos := h.constant_pos
      subfieldLExponent_pos := h.subfieldLExponent_pos
      fieldExponent_pos := h.fieldExponent_pos
      subfieldKExponent_pos := h.subfieldKExponent_pos
      deltaExponent_pos := h.deltaExponent_pos
      dimensionExponentF_nonneg := h.dimensionExponentF_nonneg
      dimensionExponentK_nonneg := h.dimensionExponentK_nonneg
      bound := ?_ }
  simpa [data.composition_outer_eq, data.outer_source_eq, data.outer_subfieldCard_eq,
    data.outer_tupleArity_eq, data.outer_Delta_eq] using h.bound

/-! ### Exponent fields of the Lemma 18.1 constituent witnesses

The `simp` lemmas below compute the exponent fields of the constituent `δ_min` witnesses (for
the raw outer term, in the small field-ratio regime), in terms of the explicit Lemma 18.1
exponent `c` and the exponents of the §9.3/§9.4 output witnesses. An exponent listed as trivial
is `1` (decay) or `0` (dimension). -/

section ConstituentExponentAccessors
variable {family : BipartiteExpanderFamily}
  {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
    lemma93PolyQ}
  (data : Lemma95R2ProducerData family input)

/-- The explicit Lemma 18.1 exponent `c`. -/
local notation "cExp" => lemma181ExplicitExponent data.composition.toLemma181Input

-- Outer-source degree term (`outerDegreeTerm`): field exponent is `c`, the rest trivial.
@[simp] theorem outerSourceDegree_subfieldLExponent_eq :
    (outerSourceDegreeFinalWitness data).subfieldLExponent = 1 := rfl
@[simp] theorem outerSourceDegree_fieldExponent_eq :
    (outerSourceDegreeFinalWitness data).fieldExponent = cExp := rfl
@[simp] theorem outerSourceDegree_subfieldKExponent_eq :
    (outerSourceDegreeFinalWitness data).subfieldKExponent = 1 := rfl
@[simp] theorem outerSourceDegree_deltaExponent_eq :
    (outerSourceDegreeFinalWitness data).deltaExponent = 1 := rfl
@[simp] theorem outerSourceDegree_dimensionExponentF_eq :
    (outerSourceDegreeFinalWitness data).dimensionExponentF = 0 := rfl
@[simp] theorem outerSourceDegree_dimensionExponentK_eq :
    (outerSourceDegreeFinalWitness data).dimensionExponentK = 0 := rfl

-- Outer-diamond subfield term (`subfieldLTerm`): subfieldL exponent is `c`.
@[simp] theorem outerDiamondSubfield_subfieldLExponent_eq :
    (outerDiamondSubfieldFinalWitness data).subfieldLExponent = cExp := rfl
@[simp] theorem outerDiamondSubfield_fieldExponent_eq :
    (outerDiamondSubfieldFinalWitness data).fieldExponent = 1 := rfl
@[simp] theorem outerDiamondSubfield_subfieldKExponent_eq :
    (outerDiamondSubfieldFinalWitness data).subfieldKExponent = 1 := rfl
@[simp] theorem outerDiamondSubfield_deltaExponent_eq :
    (outerDiamondSubfieldFinalWitness data).deltaExponent = 1 := rfl
@[simp] theorem outerDiamondSubfield_dimensionExponentF_eq :
    (outerDiamondSubfieldFinalWitness data).dimensionExponentF = 0 := rfl
@[simp] theorem outerDiamondSubfield_dimensionExponentK_eq :
    (outerDiamondSubfieldFinalWitness data).dimensionExponentK = 0 := rfl

-- Inner-raw term (`inner_scaledRpow` on `wIn`): subfieldL `= wIn.subfieldExponent · c`,
-- delta `= wIn.degreeExponent · c`, others trivial.
@[simp] theorem innerDeltaMinRpow_subfieldLExponent_eq :
    (innerDeltaMinRpowFinalWitness data).subfieldLExponent =
      data.innerOutput.deltaMin_bound.subfieldExponent * cExp := rfl
@[simp] theorem innerDeltaMinRpow_fieldExponent_eq :
    (innerDeltaMinRpowFinalWitness data).fieldExponent = 1 := rfl
@[simp] theorem innerDeltaMinRpow_subfieldKExponent_eq :
    (innerDeltaMinRpowFinalWitness data).subfieldKExponent = 1 := rfl
@[simp] theorem innerDeltaMinRpow_deltaExponent_eq :
    (innerDeltaMinRpowFinalWitness data).deltaExponent =
      data.innerOutput.deltaMin_bound.degreeExponent * cExp := rfl
@[simp] theorem innerDeltaMinRpow_dimensionExponentF_eq :
    (innerDeltaMinRpowFinalWitness data).dimensionExponentF = 0 := rfl
@[simp] theorem innerDeltaMinRpow_dimensionExponentK_eq :
    (innerDeltaMinRpowFinalWitness data).dimensionExponentK = 0 := rfl

-- Inner-threshold term (`inner_scaledRpow` on `wIn`, scaled constant): same exponents.
@[simp] theorem innerSmall_subfieldLExponent_eq :
    (innerSmallFinalWitness data).subfieldLExponent =
      data.innerOutput.deltaMin_bound.subfieldExponent * cExp := rfl
@[simp] theorem innerSmall_fieldExponent_eq :
    (innerSmallFinalWitness data).fieldExponent = 1 := rfl
@[simp] theorem innerSmall_subfieldKExponent_eq :
    (innerSmallFinalWitness data).subfieldKExponent = 1 := rfl
@[simp] theorem innerSmall_deltaExponent_eq :
    (innerSmallFinalWitness data).deltaExponent =
      data.innerOutput.deltaMin_bound.degreeExponent * cExp := rfl
@[simp] theorem innerSmall_dimensionExponentF_eq :
    (innerSmallFinalWitness data).dimensionExponentF = 0 := rfl
@[simp] theorem innerSmall_dimensionExponentK_eq :
    (innerSmallFinalWitness data).dimensionExponentK = 0 := rfl

-- Inner code-small term (`codeSmallTerm`): subfieldL `= c`, field `= c`, rest trivial.
@[simp] theorem innerCodeSmall_subfieldLExponent_eq :
    (innerCodeSmallFinalWitness_fromLemma93TargetBound data).subfieldLExponent = cExp := rfl
@[simp] theorem innerCodeSmall_fieldExponent_eq :
    (innerCodeSmallFinalWitness_fromLemma93TargetBound data).fieldExponent = cExp := rfl
@[simp] theorem innerCodeSmall_subfieldKExponent_eq :
    (innerCodeSmallFinalWitness_fromLemma93TargetBound data).subfieldKExponent = 1 := rfl
@[simp] theorem innerCodeSmall_deltaExponent_eq :
    (innerCodeSmallFinalWitness_fromLemma93TargetBound data).deltaExponent = 1 := rfl
@[simp] theorem innerCodeSmall_dimensionExponentF_eq :
    (innerCodeSmallFinalWitness_fromLemma93TargetBound data).dimensionExponentF = 0 := rfl
@[simp] theorem innerCodeSmall_dimensionExponentK_eq :
    (innerCodeSmallFinalWitness_fromLemma93TargetBound data).dimensionExponentK = 0 := rfl

-- The outer-raw/threshold/target terms go through
-- `finalRMHadDeltaBound_of_finalRMRR_scaledRpow`, which `by_cases`-splits on the OUTER field
-- ratio; in the small-ratio regime each exposes
-- `subfieldL = 1`, `field = min(wOut.field, wOut.delta, wOut.degree)·c`,
-- `subfieldK = wOut.subfield·c`, `delta = wOut.finalDelta·c`, `dimF/K = wOut.dimF/K·c`.
-- The outer ratio is over `outerInput.input.*`; we abbreviate it `outerRatioLeOne`.

/-- The outer §9.3 field ratio condition, stated over the §9.3 outer input `data.outerInput`. -/
local notation "outerRatioLeOne" =>
  ((data.outerInput.input.source.decodingDegree * data.outerInput.input.tupleArity *
      data.outerInput.input.Delta : ℕ) : ℝ) / (data.outerInput.input.source.fieldCard : ℝ) ≤ 1

/-- The generic scaled-rpow outer wrapper at scale `s`, parametrized so all three outer
constituent terms (`scale = 1`, the inner-list factor, the target-threshold factor)
reduce to it by `rfl`. -/
private def outerScaledWrapper (s : ℝ) (hs : 0 < s)
    (hsmall : s * data.outerOutput.algorithm.quality.deltaMin < 1) :
    FinalRMHadDeltaBoundWitness
      (Real.rpow (s * data.outerOutput.algorithm.quality.deltaMin)
        (lemma181ExplicitExponent data.composition.toLemma181Input))
      input.input.source.subfieldCard data.outerInput.input.source.decodingDegree
      data.outerInput.input.tupleArity data.outerInput.input.Delta
      data.outerInput.input.source.fieldCard data.outerInput.input.subfieldCard
      data.outerInput.input.source.dimension :=
  finalRMHadDeltaBound_of_finalRMRR_scaledRpow
    (deltaMin := data.outerOutput.algorithm.quality.deltaMin)
    (scale := s)
    (c := lemma181ExplicitExponent data.composition.toLemma181Input)
    (subfieldL := input.input.source.subfieldCard)
    (decodingDegree := data.outerInput.input.source.decodingDegree)
    (tupleArity := data.outerInput.input.tupleArity)
    (Delta := data.outerInput.input.Delta)
    (fieldCard := data.outerInput.input.source.fieldCard)
    (subfieldK := data.outerInput.input.subfieldCard)
    (dimension := data.outerInput.input.source.dimension)
    data.outerOutput.deltaMin_bound
    (le_of_lt data.outerOutput.algorithm.quality.deltaMin_pos)
    hsmall hs
    (lemma181ExplicitExponent_pos data.composition.toLemma181Input)
    (by exact_mod_cast Nat.lt_trans Nat.zero_lt_one data.outerInput.input.source.one_lt_fieldCard)
    data.outerInput.input.one_le_tupleArity data.outerInput.input.Delta_pos
    (Nat.succ_le_of_lt
      (Nat.lt_trans (by norm_num : 0 < 4) data.outerInput.input.dimension_gt_four))

variable {s : ℝ} (hs : 0 < s)
  (hsmall : s * data.outerOutput.algorithm.quality.deltaMin < 1)

@[simp] theorem outerScaledWrapper_subfieldLExponent_eq_of_ratio (hr : outerRatioLeOne) :
    (outerScaledWrapper data s hs hsmall).subfieldLExponent = 1 := by
  unfold outerScaledWrapper
  rw [finalRMHadDeltaBound_of_finalRMRR_scaledRpow_eq_of_finalFieldRatio_le_one
    (subfieldL := input.input.source.subfieldCard) (w := data.outerOutput.deltaMin_bound)
    (hratio := hr)]
  rfl

@[simp] theorem outerScaledWrapper_fieldExponent_eq_of_ratio (hr : outerRatioLeOne) :
    (outerScaledWrapper data s hs hsmall).fieldExponent =
      min data.outerOutput.deltaMin_bound.fieldExponent
        (min data.outerOutput.deltaMin_bound.deltaExponent
          data.outerOutput.deltaMin_bound.degreeExponent) * cExp := by
  unfold outerScaledWrapper
  rw [finalRMHadDeltaBound_of_finalRMRR_scaledRpow_eq_of_finalFieldRatio_le_one
    (subfieldL := input.input.source.subfieldCard) (w := data.outerOutput.deltaMin_bound)
    (hratio := hr)]
  rfl

@[simp] theorem outerScaledWrapper_subfieldKExponent_eq_of_ratio (hr : outerRatioLeOne) :
    (outerScaledWrapper data s hs hsmall).subfieldKExponent =
      data.outerOutput.deltaMin_bound.subfieldExponent * cExp := by
  unfold outerScaledWrapper
  rw [finalRMHadDeltaBound_of_finalRMRR_scaledRpow_eq_of_finalFieldRatio_le_one
    (subfieldL := input.input.source.subfieldCard) (w := data.outerOutput.deltaMin_bound)
    (hratio := hr)]
  rfl

@[simp] theorem outerScaledWrapper_deltaExponent_eq_of_ratio (hr : outerRatioLeOne) :
    (outerScaledWrapper data s hs hsmall).deltaExponent =
      data.outerOutput.deltaMin_bound.finalDeltaExponent * cExp := by
  unfold outerScaledWrapper
  rw [finalRMHadDeltaBound_of_finalRMRR_scaledRpow_eq_of_finalFieldRatio_le_one
    (subfieldL := input.input.source.subfieldCard) (w := data.outerOutput.deltaMin_bound)
    (hratio := hr)]
  rfl

@[simp] theorem outerScaledWrapper_dimensionExponentF_eq_of_ratio (hr : outerRatioLeOne) :
    (outerScaledWrapper data s hs hsmall).dimensionExponentF =
      data.outerOutput.deltaMin_bound.dimensionExponentF * cExp := by
  unfold outerScaledWrapper
  rw [finalRMHadDeltaBound_of_finalRMRR_scaledRpow_eq_of_finalFieldRatio_le_one
    (subfieldL := input.input.source.subfieldCard) (w := data.outerOutput.deltaMin_bound)
    (hratio := hr)]
  rfl

@[simp] theorem outerScaledWrapper_dimensionExponentK_eq_of_ratio (hr : outerRatioLeOne) :
    (outerScaledWrapper data s hs hsmall).dimensionExponentK =
      data.outerOutput.deltaMin_bound.dimensionExponentK * cExp := by
  unfold outerScaledWrapper
  rw [finalRMHadDeltaBound_of_finalRMRR_scaledRpow_eq_of_finalFieldRatio_le_one
    (subfieldL := input.input.source.subfieldCard) (w := data.outerOutput.deltaMin_bound)
    (hratio := hr)]
  rfl

/-! #### Outer constituent conditional accessors (small-ratio regime).
Each outer constituent's exponent fields are `rfl`-equal to those of `outerScaledWrapper` at the
matching scale (the deltaMin index differs by `1·` / `composition.outer = outerOutput.algorithm`,
which the exponent fields ignore), so under the ratio they reduce via the wrapper accessors. -/

private theorem outer_hs1 : (0 : ℝ) < 1 := by norm_num
private theorem outer_hsmall1 :
    (1 : ℝ) * data.outerOutput.algorithm.quality.deltaMin < 1 := by
  simpa using data.outerOutput.algorithm.quality.deltaMin_lt_one

-- Raw outer term (scale 1).
@[simp] theorem outerDeltaMinRpow_subfieldLExponent_eq_of_ratio (hr : outerRatioLeOne) :
    (outerDeltaMinRpowFinalWitness data).subfieldLExponent = 1 :=
  (outerScaledWrapper_subfieldLExponent_eq_of_ratio data (by norm_num : (0:ℝ) < 1) (outer_hsmall1 data) hr)
@[simp] theorem outerDeltaMinRpow_fieldExponent_eq_of_ratio (hr : outerRatioLeOne) :
    (outerDeltaMinRpowFinalWitness data).fieldExponent =
      min data.outerOutput.deltaMin_bound.fieldExponent
        (min data.outerOutput.deltaMin_bound.deltaExponent
          data.outerOutput.deltaMin_bound.degreeExponent) * cExp :=
  (outerScaledWrapper_fieldExponent_eq_of_ratio data (by norm_num : (0:ℝ) < 1) (outer_hsmall1 data) hr)
@[simp] theorem outerDeltaMinRpow_subfieldKExponent_eq_of_ratio (hr : outerRatioLeOne) :
    (outerDeltaMinRpowFinalWitness data).subfieldKExponent =
      data.outerOutput.deltaMin_bound.subfieldExponent * cExp :=
  (outerScaledWrapper_subfieldKExponent_eq_of_ratio data (by norm_num : (0:ℝ) < 1) (outer_hsmall1 data) hr)
@[simp] theorem outerDeltaMinRpow_deltaExponent_eq_of_ratio (hr : outerRatioLeOne) :
    (outerDeltaMinRpowFinalWitness data).deltaExponent =
      data.outerOutput.deltaMin_bound.finalDeltaExponent * cExp :=
  (outerScaledWrapper_deltaExponent_eq_of_ratio data (by norm_num : (0:ℝ) < 1) (outer_hsmall1 data) hr)
@[simp] theorem outerDeltaMinRpow_dimensionExponentF_eq_of_ratio (hr : outerRatioLeOne) :
    (outerDeltaMinRpowFinalWitness data).dimensionExponentF =
      data.outerOutput.deltaMin_bound.dimensionExponentF * cExp :=
  (outerScaledWrapper_dimensionExponentF_eq_of_ratio data (by norm_num : (0:ℝ) < 1) (outer_hsmall1 data) hr)
@[simp] theorem outerDeltaMinRpow_dimensionExponentK_eq_of_ratio (hr : outerRatioLeOne) :
    (outerDeltaMinRpowFinalWitness data).dimensionExponentK =
      data.outerOutput.deltaMin_bound.dimensionExponentK * cExp :=
  (outerScaledWrapper_dimensionExponentK_eq_of_ratio data (by norm_num : (0:ℝ) < 1) (outer_hsmall1 data) hr)

end ConstituentExponentAccessors

/-- The eight-fold `min`/`max` combiner over the eight §18.1 constituent witnesses, in the
small field-ratio regime.  Its exponent fields are exactly the displayed Lemma 9.5 `δ_min`
exponents; `deltaMinBound` copies its exponent fields directly, so `deltaMinBound_exponent_caps`
reasons about this witness (whose exponents reduce by `rfl` through the combiner accessors). -/
def deltaMinBoundWAll
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    (hsubfieldL : 1 ≤ input.input.source.subfieldCard)
    (hsubfieldK : 1 ≤ input.input.subfieldKCard)
    (hDelta : 1 ≤ input.input.Delta)
    (hdimension : 1 ≤ input.input.source.rm.dimension)
    (hfield : 0 < (input.input.source.rm.fieldCard : ℝ))
    (hratio' :
      ((input.input.source.rm.decodingDegree * input.input.tupleArity *
        input.input.Delta : ℕ) : ℝ) / (input.input.source.rm.fieldCard : ℝ) ≤ 1) :
    FinalRMHadDeltaBoundWitness
      (max
        (Real.rpow
          ((((data.composition.toLemma181Input.inner.source.rm.decodingDegree : ℝ) /
                (data.composition.toLemma181Input.inner.source.rm.fieldCard : ℝ)) +
              (1 : ℝ) / (data.composition.toLemma181Input.inner.source.subfieldCard : ℝ)) *
            ((data.composition.toLemma181Input.inner_list_polynomial.constant + 2) *
              (data.composition.toLemma181Input.inner_list_polynomial.constant *
                Real.rpow (data.composition.toLemma181Input.inner_list_polynomial.constant + 2)
                  data.composition.toLemma181Input.inner_list_polynomial.exponent)))
          (lemma181ExplicitExponent data.composition.toLemma181Input))
        (max
              (Real.rpow
                (data.composition.inner.quality.deltaMin *
                  (data.composition.toLemma181Input.inner_list_polynomial.constant + 2))
                (lemma181ExplicitExponent data.composition.toLemma181Input))
              (max
                (Real.rpow data.composition.inner.quality.deltaMin
                  (lemma181ExplicitExponent data.composition.toLemma181Input))
                (max
                  (Real.rpow data.composition.outer.quality.deltaMin
                    (lemma181ExplicitExponent data.composition.toLemma181Input))
                  (max
                    (Real.rpow
                      ((data.composition.outer.source.decodingDegree : ℝ) /
                        (data.composition.outer.source.fieldCard : ℝ))
                      (lemma181ExplicitExponent data.composition.toLemma181Input))
                    (Real.rpow ((1 : ℝ) / (data.composition.outerDiamond.subfieldCard : ℝ))
                      (lemma181ExplicitExponent data.composition.toLemma181Input)))))))
      input.input.source.subfieldCard input.input.source.rm.decodingDegree
      input.input.tupleArity input.input.Delta input.input.source.rm.fieldCard
      input.input.subfieldKCard input.input.source.rm.dimension :=
  finalRMHadDeltaBound_max_of_finalFieldRatio_le_one
    (data.innerCodeSmallFinalWitness_fromLemma93TargetBound)
        (finalRMHadDeltaBound_max_of_finalFieldRatio_le_one
          (data.innerSmallFinalWitness)
          (finalRMHadDeltaBound_max_of_finalFieldRatio_le_one
            (data.innerDeltaMinRpowFinalWitness)
            (finalRMHadDeltaBound_max_of_finalFieldRatio_le_one
              (data.outerDeltaMinRpowFinalWitness)
              (finalRMHadDeltaBound_max_of_finalFieldRatio_le_one
                (data.outerSourceDegreeFinalWitness)
                (data.outerDiamondSubfieldFinalWitness)
                hsubfieldL hsubfieldK hDelta hdimension hfield hratio')
              hsubfieldL hsubfieldK hDelta hdimension hfield hratio')
            hsubfieldL hsubfieldK hDelta hdimension hfield hratio')
          hsubfieldL hsubfieldK hDelta hdimension hfield hratio')
    hsubfieldL hsubfieldK hDelta hdimension hfield hratio'

/--
The final §9.5 `δ_min` witness for `Lemma95R2ProducerData`: the absorption of the eight
Lemma 18.1 terms into the four displayed Lemma 9.5 terms.
-/
def deltaMinBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    lemma95DeltaMinBound input.input data.composition := by
  let X : ℝ :=
    ((input.input.source.rm.decodingDegree * input.input.tupleArity *
      input.input.Delta : ℕ) : ℝ) / (input.input.source.rm.fieldCard : ℝ)
  by_cases hratio : X ≤ 1
  · have hsubfieldL : 1 ≤ input.input.source.subfieldCard :=
      le_of_lt input.input.source.one_lt_subfieldCard
    have hsubfieldK : 1 ≤ input.input.subfieldKCard :=
      le_of_lt input.input.one_lt_subfieldKCard
    have hDelta : 1 ≤ input.input.Delta :=
      Nat.succ_le_of_lt input.input.Delta_pos
    have hdimension : 1 ≤ input.input.source.rm.dimension := by
      exact Nat.succ_le_of_lt
        (Nat.lt_trans (by norm_num : 0 < 4) input.input.dimension_gt_four)
    have hfield : 0 < (input.input.source.rm.fieldCard : ℝ) := by
      exact_mod_cast Nat.lt_trans Nat.zero_lt_one input.input.source.rm.one_lt_fieldCard
    have hratio' :
        ((input.input.source.rm.decodingDegree * input.input.tupleArity *
          input.input.Delta : ℕ) : ℝ) / (input.input.source.rm.fieldCard : ℝ) ≤ 1 := by
      simpa [X] using hratio
    let wAll := data.deltaMinBoundWAll hsubfieldL hsubfieldK hDelta hdimension hfield hratio'
    -- Set the final exponent fields directly from `wAll` (so the 8-fold min/max combiner
    -- exponents reduce by `rfl`); only `bound` carries the deltaMin index-alignment cast.
    refine
      { constant := wAll.constant
        subfieldLExponent := wAll.subfieldLExponent
        fieldExponent := wAll.fieldExponent
        subfieldKExponent := wAll.subfieldKExponent
        deltaExponent := wAll.deltaExponent
        dimensionExponentF := wAll.dimensionExponentF
        dimensionExponentK := wAll.dimensionExponentK
        constant_pos := wAll.constant_pos
        subfieldLExponent_pos := wAll.subfieldLExponent_pos
        fieldExponent_pos := wAll.fieldExponent_pos
        subfieldKExponent_pos := wAll.subfieldKExponent_pos
        deltaExponent_pos := wAll.deltaExponent_pos
        dimensionExponentF_nonneg := wAll.dimensionExponentF_nonneg
        dimensionExponentK_nonneg := wAll.dimensionExponentK_nonneg
        bound := ?_ }
    simpa [lemma95DeltaMinBound, lemma181CompositionDeltaMin, deltaMinBoundWAll,
      Section18CompositionInput.toLemma181Input, wAll] using wAll.bound
  · have hratio_ge :
        1 ≤
          ((input.input.source.rm.decodingDegree * input.input.tupleArity *
            input.input.Delta : ℕ) : ℝ) / (input.input.source.rm.fieldCard : ℝ) := by
      exact le_of_lt (lt_of_not_ge (by simpa [X] using hratio))
    have hdelta_le_one :
        lemma181CompositionDeltaMin data.composition.toLemma181Input
            (lemma181ExplicitExponent data.composition.toLemma181Input) ≤ 1 :=
      le_of_lt (lemma181CompositionDeltaMin_explicit_lt_one data.composition.toLemma181Input)
    exact
      finalRMHadDeltaBound_of_le_one_of_finalFieldRatio_ge_one
        hdelta_le_one hratio_ge

/-- The §9.3 outer field ratio is at most one whenever the §9.5 field ratio is, via the
source/arity/`Delta` alignment equalities of `Lemma95R2ProducerData`. -/
theorem outerFieldRatio_le_one_of_finalFieldRatio_le_one
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    (hratio' :
      ((input.input.source.rm.decodingDegree * input.input.tupleArity *
        input.input.Delta : ℕ) : ℝ) / (input.input.source.rm.fieldCard : ℝ) ≤ 1) :
    ((data.outerInput.input.source.decodingDegree * data.outerInput.input.tupleArity *
        data.outerInput.input.Delta : ℕ) : ℝ) / (data.outerInput.input.source.fieldCard : ℝ)
      ≤ 1 := by
  rw [data.outer_source_eq, data.outer_tupleArity_eq, data.outer_Delta_eq]
  exact hratio'

section DeltaMinBoundWAllReductions
variable {family : BipartiteExpanderFamily}
  {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
    lemma93PolyQ}
  (data : Lemma95R2ProducerData family input)
  (hsubfieldL : 1 ≤ input.input.source.subfieldCard)
  (hsubfieldK : 1 ≤ input.input.subfieldKCard)
  (hDelta : 1 ≤ input.input.Delta)
  (hdimension : 1 ≤ input.input.source.rm.dimension)
  (hfield : 0 < (input.input.source.rm.fieldCard : ℝ))
  (hratio' :
    ((input.input.source.rm.decodingDegree * input.input.tupleArity *
      input.input.Delta : ℕ) : ℝ) / (input.input.source.rm.fieldCard : ℝ) ≤ 1)

set_option maxHeartbeats 1000000 in
/-- Lower cap on the combiner's subfield-`L` exponent. -/
theorem deltaMinBoundWAll_subfieldLExponent_cap :
    min (data.innerOutput.deltaMin_bound.subfieldExponent *
        lemma181ExplicitExponent data.composition.toLemma181Input)
      (min (lemma181ExplicitExponent data.composition.toLemma181Input) 1) ≤
    (data.deltaMinBoundWAll hsubfieldL hsubfieldK hDelta hdimension hfield hratio').subfieldLExponent := by
  have hr := data.outerFieldRatio_le_one_of_finalFieldRatio_le_one hratio'
  simp only [deltaMinBoundWAll, finalRMHadDeltaBound_max_subfieldLExponent_eq,
    outerSourceDegree_subfieldLExponent_eq, outerDiamondSubfield_subfieldLExponent_eq,
    innerDeltaMinRpow_subfieldLExponent_eq, innerSmall_subfieldLExponent_eq,
    innerCodeSmall_subfieldLExponent_eq,
    outerDeltaMinRpow_subfieldLExponent_eq_of_ratio data hr,
    le_min_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    solve_by_elim (maxDepth := 10) [min_le_left, min_le_right, le_refl, le_trans]

set_option maxHeartbeats 1000000 in
/-- Lower cap on the combiner's field exponent. -/
theorem deltaMinBoundWAll_fieldExponent_cap :
    min (min data.outerOutput.deltaMin_bound.fieldExponent
          (min data.outerOutput.deltaMin_bound.deltaExponent
            data.outerOutput.deltaMin_bound.degreeExponent) *
        lemma181ExplicitExponent data.composition.toLemma181Input)
      (min (lemma181ExplicitExponent data.composition.toLemma181Input) 1) ≤
    (data.deltaMinBoundWAll hsubfieldL hsubfieldK hDelta hdimension hfield hratio').fieldExponent := by
  have hr := data.outerFieldRatio_le_one_of_finalFieldRatio_le_one hratio'
  simp only [deltaMinBoundWAll, finalRMHadDeltaBound_max_fieldExponent_eq,
    outerSourceDegree_fieldExponent_eq, outerDiamondSubfield_fieldExponent_eq,
    innerDeltaMinRpow_fieldExponent_eq, innerSmall_fieldExponent_eq,
    innerCodeSmall_fieldExponent_eq,
    outerDeltaMinRpow_fieldExponent_eq_of_ratio data hr,
    le_min_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    solve_by_elim (maxDepth := 10) [min_le_left, min_le_right, le_refl, le_trans]

set_option maxHeartbeats 1000000 in
/-- Lower cap on the combiner's subfield-`K` exponent. -/
theorem deltaMinBoundWAll_subfieldKExponent_cap :
    min (data.outerOutput.deltaMin_bound.subfieldExponent *
        lemma181ExplicitExponent data.composition.toLemma181Input) 1 ≤
    (data.deltaMinBoundWAll hsubfieldL hsubfieldK hDelta hdimension hfield hratio').subfieldKExponent := by
  have hr := data.outerFieldRatio_le_one_of_finalFieldRatio_le_one hratio'
  simp only [deltaMinBoundWAll, finalRMHadDeltaBound_max_subfieldKExponent_eq,
    outerSourceDegree_subfieldKExponent_eq, outerDiamondSubfield_subfieldKExponent_eq,
    innerDeltaMinRpow_subfieldKExponent_eq, innerSmall_subfieldKExponent_eq,
    innerCodeSmall_subfieldKExponent_eq,
    outerDeltaMinRpow_subfieldKExponent_eq_of_ratio data hr,
    le_min_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    solve_by_elim (maxDepth := 10) [min_le_left, min_le_right, le_refl, le_trans]

set_option maxHeartbeats 1000000 in
/-- Lower cap on the combiner's `Δ` exponent. -/
theorem deltaMinBoundWAll_deltaExponent_cap :
    min (data.innerOutput.deltaMin_bound.degreeExponent *
        lemma181ExplicitExponent data.composition.toLemma181Input)
      (min (data.outerOutput.deltaMin_bound.finalDeltaExponent *
          lemma181ExplicitExponent data.composition.toLemma181Input) 1) ≤
    (data.deltaMinBoundWAll hsubfieldL hsubfieldK hDelta hdimension hfield hratio').deltaExponent := by
  have hr := data.outerFieldRatio_le_one_of_finalFieldRatio_le_one hratio'
  simp only [deltaMinBoundWAll, finalRMHadDeltaBound_max_deltaExponent_eq,
    outerSourceDegree_deltaExponent_eq, outerDiamondSubfield_deltaExponent_eq,
    innerDeltaMinRpow_deltaExponent_eq, innerSmall_deltaExponent_eq,
    innerCodeSmall_deltaExponent_eq,
    outerDeltaMinRpow_deltaExponent_eq_of_ratio data hr,
    le_min_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    solve_by_elim (maxDepth := 10) [min_le_left, min_le_right, le_refl, le_trans]

set_option maxHeartbeats 1000000 in
/-- Upper cap on the combiner's dim-`F` exponent. -/
theorem deltaMinBoundWAll_dimensionExponentF_cap :
    (data.deltaMinBoundWAll hsubfieldL hsubfieldK hDelta hdimension hfield hratio').dimensionExponentF ≤
      max (data.outerOutput.deltaMin_bound.dimensionExponentF *
        lemma181ExplicitExponent data.composition.toLemma181Input) 0 := by
  have hr := data.outerFieldRatio_le_one_of_finalFieldRatio_le_one hratio'
  simp only [deltaMinBoundWAll, finalRMHadDeltaBound_max_dimensionExponentF_eq,
    outerSourceDegree_dimensionExponentF_eq, outerDiamondSubfield_dimensionExponentF_eq,
    innerDeltaMinRpow_dimensionExponentF_eq, innerSmall_dimensionExponentF_eq,
    innerCodeSmall_dimensionExponentF_eq,
    outerDeltaMinRpow_dimensionExponentF_eq_of_ratio data hr,
    max_le_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    solve_by_elim (maxDepth := 10) [le_max_left, le_max_right, le_refl, le_trans]

set_option maxHeartbeats 1000000 in
/-- Upper cap on the combiner's dim-`K` exponent. -/
theorem deltaMinBoundWAll_dimensionExponentK_cap :
    (data.deltaMinBoundWAll hsubfieldL hsubfieldK hDelta hdimension hfield hratio').dimensionExponentK ≤
      max (data.outerOutput.deltaMin_bound.dimensionExponentK *
        lemma181ExplicitExponent data.composition.toLemma181Input) 0 := by
  have hr := data.outerFieldRatio_le_one_of_finalFieldRatio_le_one hratio'
  simp only [deltaMinBoundWAll, finalRMHadDeltaBound_max_dimensionExponentK_eq,
    outerSourceDegree_dimensionExponentK_eq, outerDiamondSubfield_dimensionExponentK_eq,
    innerDeltaMinRpow_dimensionExponentK_eq, innerSmall_dimensionExponentK_eq,
    innerCodeSmall_dimensionExponentK_eq,
    outerDeltaMinRpow_dimensionExponentK_eq_of_ratio data hr,
    max_le_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    solve_by_elim (maxDepth := 10) [le_max_left, le_max_right, le_refl, le_trans]

end DeltaMinBoundWAllReductions

set_option maxHeartbeats 1000000 in
/-- The six exponent caps on the §9.5 `δ_min` witness.

In the small field-ratio regime the eight-fold combiner witness `deltaMinBoundWAll` exposes the
four displayed decay exponents (subfield-`L`, field, subfield-`K`, `Δ`) bounded below by the
displayed `min` of the exponents of the §9.3/§9.4 output witnesses scaled by the explicit
Lemma 18.1 exponent `c`, and the two dimension exponents bounded above by the corresponding `max`.

The `(1-α)`-dependence enters through the §9.4 inner witness' `degreeExponent` (the `1-α` of
`rmHadInnerDeltaWitness`) in the `Δ` cap, and through the §9.3 outer witness'
`finalDeltaExponent`/`degreeExponent` (carrying `(1-α)/4`). All exponents are expressed in
terms of the exponents of the output witnesses, not as numeric literals. -/
theorem deltaMinBound_exponent_caps
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input)
    (hsubfieldL : 1 ≤ input.input.source.subfieldCard)
    (hsubfieldK : 1 ≤ input.input.subfieldKCard)
    (hDelta : 1 ≤ input.input.Delta)
    (hdimension : 1 ≤ input.input.source.rm.dimension)
    (hfield : 0 < (input.input.source.rm.fieldCard : ℝ))
    (hratio' :
      ((input.input.source.rm.decodingDegree * input.input.tupleArity *
        input.input.Delta : ℕ) : ℝ) / (input.input.source.rm.fieldCard : ℝ) ≤ 1) :
    let c := lemma181ExplicitExponent data.composition.toLemma181Input
    let wIn := data.innerOutput.deltaMin_bound
    let wOut := data.outerOutput.deltaMin_bound
    let w := data.deltaMinBoundWAll hsubfieldL hsubfieldK hDelta hdimension hfield hratio'
    -- decay exponents bounded below
    (min (wIn.subfieldExponent * c) (min c 1) ≤ w.subfieldLExponent) ∧
    (min (min wOut.fieldExponent (min wOut.deltaExponent wOut.degreeExponent) * c)
        (min c 1) ≤ w.fieldExponent) ∧
    (min (wOut.subfieldExponent * c) 1 ≤ w.subfieldKExponent) ∧
    (min (wIn.degreeExponent * c) (min (wOut.finalDeltaExponent * c) 1) ≤ w.deltaExponent) ∧
    -- dimension exponents bounded above
    (w.dimensionExponentF ≤ max (wOut.dimensionExponentF * c) 0) ∧
    (w.dimensionExponentK ≤ max (wOut.dimensionExponentK * c) 0) := by
  intro c wIn wOut w
  exact
    ⟨data.deltaMinBoundWAll_subfieldLExponent_cap hsubfieldL hsubfieldK hDelta hdimension hfield
        hratio',
      data.deltaMinBoundWAll_fieldExponent_cap hsubfieldL hsubfieldK hDelta hdimension hfield
        hratio',
      data.deltaMinBoundWAll_subfieldKExponent_cap hsubfieldL hsubfieldK hDelta hdimension hfield
        hratio',
      data.deltaMinBoundWAll_deltaExponent_cap hsubfieldL hsubfieldK hDelta hdimension hfield
        hratio',
      data.deltaMinBoundWAll_dimensionExponentF_cap hsubfieldL hsubfieldK hDelta hdimension hfield
        hratio',
      data.deltaMinBoundWAll_dimensionExponentK_cap hsubfieldL hsubfieldK hDelta hdimension hfield
        hratio'⟩

/-- The §18 composition preserves the extension degree from the §9.5 source. -/
theorem composition_inner_extensionDegree_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.source.extensionDegree = input.input.source.extensionDegree := by
  rw [data.composition_inner_eq]
  rw [data.innerOutput.source_eq]
  exact data.inner_extensionDegree_eq

/-- The concrete §9.4 inner input is the RM-Hadamard domain associated with the §9.3
outer target, so its monomial count is `binom(w+d₁,w)`. -/
theorem innerInput_monomialCount_eq_outerTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    rmHadMonomialCount data.innerInput.source =
      Nat.choose
        (data.outerOutput.algorithm.target.dimension +
          data.outerOutput.algorithm.target.encodingDegree)
        data.outerOutput.algorithm.target.dimension := by
  unfold rmHadMonomialCount
  rw [data.inner_source_rm_eq]

/-- The concrete §9.4 inner input has associated Hadamard dimension `M · τ`, where
`M = binom(w+d₁,w)` and `τ` is the §9.5 source extension degree. -/
theorem innerInput_associatedHadamardDimension_eq_outerTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    rmHadAssociatedHadamardDimension data.innerInput.source =
      Nat.choose
        (data.outerOutput.algorithm.target.dimension +
          data.outerOutput.algorithm.target.encodingDegree)
        data.outerOutput.algorithm.target.dimension * input.input.source.extensionDegree := by
  unfold rmHadAssociatedHadamardDimension
  rw [data.innerInput_monomialCount_eq_outerTarget, data.inner_extensionDegree_eq]

/-- The §9.4 input is invoked at the paper's concrete arity
`T(Delta)^4 * k + 2 + 1`. -/
theorem innerInput_tupleArity_eq_input_T_four_formula
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.innerInput.tupleArity =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
          input.input.tupleArity +
        2 + 1 := by
  rw [data.inner_tupleArity_eq, data.outerOutput_degLeft_eq_input_T_four,
    data.outerOutput_tupleArity_eq_input, data.outerOutput_depth_eq_two]

/-- The §9.4 input contains one tuple for each point of the §9.3 outer target's
extended affine space, with the field cardinality rewritten to the original `|F|`. -/
theorem innerInput_tupleCount_eq_inputField_extendedTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.innerInput.tupleCount =
      input.input.source.rm.fieldCard ^ (data.outerOutput.algorithm.target.dimension + 1) := by
  rw [data.inner_tupleCount_eq, data.outerOutput_target_fieldCard_eq_input]

/-- The §9.4 output source has RM part equal to the §9.3 outer target. -/
theorem innerOutput_source_rm_eq_outerTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.innerOutput.algorithm.source.rm = data.outerOutput.algorithm.target := by
  rw [data.innerOutput.source_eq]
  exact data.inner_source_rm_eq

/-- The §9.4 output source keeps the §9.5 Hadamard subfield cardinality. -/
theorem innerOutput_source_subfield_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.innerOutput.algorithm.source.subfieldCard = input.input.source.subfieldCard := by
  rw [data.innerOutput.source_eq]
  exact data.inner_subfield_eq

/-- The §9.4 output source keeps the §9.5 extension degree. -/
theorem innerOutput_source_extensionDegree_eq_input
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.innerOutput.algorithm.source.extensionDegree = input.input.source.extensionDegree := by
  rw [data.innerOutput.source_eq]
  exact data.inner_extensionDegree_eq

/-- The §9.4 output source has the §9.5 paper monomial count
`M = binom(w+d₁,w)` for the §9.3 outer target. -/
theorem innerOutput_monomialCount_eq_outerTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    rmHadMonomialCount data.innerOutput.algorithm.source =
      Nat.choose
        (data.outerOutput.algorithm.target.dimension +
          data.outerOutput.algorithm.target.encodingDegree)
        data.outerOutput.algorithm.target.dimension := by
  rw [data.innerOutput.source_eq]
  exact data.innerInput_monomialCount_eq_outerTarget

/-- The §9.4 output source has associated Hadamard dimension `M · τ` for the
outer target and the §9.5 extension degree. -/
theorem innerOutput_associatedHadamardDimension_eq_outerTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    rmHadAssociatedHadamardDimension data.innerOutput.algorithm.source =
      Nat.choose
        (data.outerOutput.algorithm.target.dimension +
          data.outerOutput.algorithm.target.encodingDegree)
        data.outerOutput.algorithm.target.dimension * input.input.source.extensionDegree := by
  rw [data.innerOutput.source_eq]
  exact data.innerInput_associatedHadamardDimension_eq_outerTarget

/-- The §18 composition inner source has the §9.5 paper monomial count
`M = binom(w+d₁,w)` for the §9.3 outer target. -/
theorem composition_inner_monomialCount_eq_outerTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    rmHadMonomialCount data.composition.inner.source =
      Nat.choose
        (data.composition.outer.target.dimension +
          data.composition.outer.target.encodingDegree)
        data.composition.outer.target.dimension := by
  unfold rmHadMonomialCount
  rw [data.composition_inner_source_rm_eq_outerTarget, data.composition_outer_eq]

/-- The §18 composition inner source has associated Hadamard dimension `M · τ`, where
`M = binom(w+d₁,w)` for the §9.3 outer target. -/
theorem composition_inner_associatedHadamardDimension_eq_outerTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    rmHadAssociatedHadamardDimension data.composition.inner.source =
      Nat.choose
        (data.composition.outer.target.dimension +
          data.composition.outer.target.encodingDegree)
        data.composition.outer.target.dimension * input.input.source.extensionDegree := by
  unfold rmHadAssociatedHadamardDimension
  rw [data.composition_inner_monomialCount_eq_outerTarget,
    data.composition_inner_extensionDegree_eq_input]

/-- The paper's §9.5 `k' = degleft_out * k + depth_out + 1` inner arity, expressed on the
§9.4 output. -/
theorem innerOutput_tupleArity_eq_outer_formula
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.innerOutput.algorithm.tupleArity =
      data.outerOutput.algorithm.params.degLeft * data.outerOutput.algorithm.tupleArity +
        data.outerOutput.algorithm.params.depth + 1 := by
  rw [← data.composition_inner_eq, ← data.composition_outer_eq]
  exact data.composition.inner_tupleArity_eq

/-- The paper's §9.5 `k'` formula rewritten with the original tuple arity `k`. -/
theorem innerOutput_tupleArity_eq_input_formula
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.innerOutput.algorithm.tupleArity =
      data.outerOutput.algorithm.params.degLeft * input.input.tupleArity +
        data.outerOutput.algorithm.params.depth + 1 := by
  rw [data.innerOutput_tupleArity_eq_outer_formula, data.outerOutput_tupleArity_eq_input]

/-- The §9.5 inner §9.4 output is invoked at the concrete arity
`T(Delta)^4 * k + 2 + 1`. -/
theorem innerOutput_tupleArity_eq_input_T_four_formula
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.innerOutput.algorithm.tupleArity =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
          input.input.tupleArity +
        2 + 1 := by
  rw [data.innerOutput_tupleArity_eq_input_formula, data.outerOutput_degLeft_eq_input_T_four,
    data.outerOutput_depth_eq_two]

/-- The paper's §9.5 inner tuple count `|F|^(w+1)`, expressed on the §9.4
output. -/
theorem innerOutput_tupleCount_eq_outer_extendedTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.innerOutput.algorithm.tupleCount =
      data.outerOutput.algorithm.target.fieldCard ^
        (data.outerOutput.algorithm.target.dimension + 1) := by
  rw [← data.composition_inner_eq, ← data.composition_outer_eq]
  exact data.composition.inner_tupleCount_eq

/-- The paper's §9.5 inner tuple count with the base field rewritten to the original `|F|`. -/
theorem innerOutput_tupleCount_eq_inputField_extendedTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.innerOutput.algorithm.tupleCount =
      input.input.source.rm.fieldCard ^ (data.outerOutput.algorithm.target.dimension + 1) := by
  rw [data.innerOutput_tupleCount_eq_outer_extendedTarget,
    data.outerOutput_target_fieldCard_eq_input]

/-- The §18 composition has the same inner arity formula as the concrete §9.4 invocation. -/
theorem composition_inner_tupleArity_eq_outer_formula
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.tupleArity =
      data.composition.outer.params.degLeft * data.composition.outer.tupleArity +
        data.composition.outer.params.depth + 1 :=
  data.composition.inner_tupleArity_eq

/-- The §18 composition's inner arity formula rewritten with the original tuple arity `k`. -/
theorem composition_inner_tupleArity_eq_input_formula
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.tupleArity =
      data.composition.outer.params.degLeft * input.input.tupleArity +
        data.composition.outer.params.depth + 1 := by
  rw [data.composition_inner_tupleArity_eq_outer_formula,
    data.composition_outer_tupleArity_eq_input]

/-- The §18 composition inner graph has the concrete §9.5 arity
`T(Delta)^4 * k + 2 + 1`. -/
theorem composition_inner_tupleArity_eq_input_T_four_formula
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.tupleArity =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
          input.input.tupleArity +
        2 + 1 := by
  rw [data.composition_inner_tupleArity_eq_input_formula,
    data.composition_outer_degLeft_eq_input_T_four, data.composition_outer_depth_eq_two]

/-- The §18 composition has the same extended-target count as the concrete §9.4 invocation. -/
theorem composition_inner_tupleCount_eq_outer_extendedTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.tupleCount =
      data.composition.outer.target.fieldCard ^ (data.composition.outer.target.dimension + 1) :=
  data.composition.inner_tupleCount_eq

/-- The §18 composition's inner tuple count with the base field rewritten to the original `|F|`. -/
theorem composition_inner_tupleCount_eq_inputField_extendedTarget
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    data.composition.inner.tupleCount =
      input.input.source.rm.fieldCard ^ (data.composition.outer.target.dimension + 1) := by
  rw [data.composition_inner_tupleCount_eq_outer_extendedTarget,
    data.composition_outer_target_fieldCard_eq_input]

/--
The raw §9.5 size multiplication over the §9.3/§9.4 outputs of `Lemma95R2ProducerData`.

This proves the algebraic product of the §9.3 outer size bound and the §9.4 inner size
bound.  The visible inner tuple count, monomial count, and inner `Delta` are absorbed into
the displayed Lemma 9.5 size estimate in `sizeProductBound`.
-/
theorem sizeProductRawBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    lemma95SizeProductRawBound input.input data.toR2Data.composition data.innerInput.Delta := by
  unfold lemma95SizeProductRawBound
  change ∃ C cOuter cInner : ℝ, 0 < C ∧ 0 ≤ cOuter ∧ 0 ≤ cInner ∧
    ((data.composition.outer.params.size * data.composition.inner.params.size : ℕ) : ℝ) ≤
      C *
        (((input.input.tupleCount +
          input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
        Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter *
        Real.rpow (input.input.subfieldKCard : ℝ)
          (2 * (input.input.source.rm.dimension : ℝ)) *
        (input.input.Delta : ℝ) ^ (4 : ℕ) *
        (data.composition.inner.tupleCount : ℝ) *
        Real.rpow (input.input.source.rm.fieldCard : ℝ)
          (cInner * (rmHadMonomialCount data.composition.inner.source : ℝ)) *
        (data.innerInput.Delta : ℝ)
  obtain ⟨Couter, couter, hCouter, hcouter, houter⟩ := data.outerOutput.size_bound
  obtain ⟨Cinner, cinner, hCinner, hcinner, hinner⟩ := data.innerOutput.size_bound
  have houterComp :
      ((data.composition.outer.params.size : ℕ) : ℝ) ≤
        Couter *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) couter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) := by
    rw [data.composition_outer_eq]
    simpa [data.outer_source_eq, data.outer_subfieldCard_eq, data.outer_tupleCount_eq,
      data.outer_Delta_eq] using houter
  have hinnerComp :
      ((data.composition.inner.params.size : ℕ) : ℝ) ≤
        Cinner * (data.composition.inner.tupleCount : ℝ) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cinner * (rmHadMonomialCount data.composition.inner.source : ℝ)) *
          (data.innerInput.Delta : ℝ) := by
    rw [data.composition_inner_eq]
    simpa [data.innerOutput.tupleCount_eq, data.innerOutput.source_eq,
      data.inner_source_rm_eq, data.outerOutput_target_fieldCard_eq_input] using hinner
  have houterBound_nonneg :
      0 ≤
        Couter *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) couter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) :=
    (by positivity :
      0 ≤ ((data.composition.outer.params.size : ℕ) : ℝ)).trans houterComp
  refine ⟨Couter * Cinner, couter, cinner, by positivity, hcouter, hcinner, ?_⟩
  calc
    ((data.composition.outer.params.size * data.composition.inner.params.size : ℕ) : ℝ)
        = ((data.composition.outer.params.size : ℕ) : ℝ) *
          ((data.composition.inner.params.size : ℕ) : ℝ) := by
          norm_num [Nat.cast_mul]
    _ ≤
        (Couter *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) couter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ)) *
        (Cinner * (data.composition.inner.tupleCount : ℝ) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cinner * (rmHadMonomialCount data.composition.inner.source : ℝ)) *
          (data.innerInput.Delta : ℝ)) := by
          exact mul_le_mul houterComp hinnerComp (by positivity) houterBound_nonneg
    _ =
        Couter * Cinner *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) couter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) *
          (data.composition.inner.tupleCount : ℝ) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cinner * (rmHadMonomialCount data.composition.inner.source : ℝ)) *
          (data.innerInput.Delta : ℝ) := by
          ring

/--
The raw §9.5 size multiplication in the paper's inner-parameter notation:
the inner tuple count is `|F|^(w+1)` and the inner monomial count is
`binom(w+d₁,w)`.
-/
theorem sizeProductPaperRawBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    lemma95SizeProductPaperRawBound input.input data.toR2Data.composition
      data.innerInput.Delta := by
  simpa [Lemma95R2ProducerData.toR2Data, lemma95SizeProductRawBound,
    lemma95SizeProductPaperRawBound,
    data.composition_inner_tupleCount_eq_inputField_extendedTarget,
    data.composition_inner_monomialCount_eq_outerTarget, Nat.cast_pow]
    using data.sizeProductRawBound

/--
The final §9.5 size product bound over the §9.3/§9.4 outputs of `Lemma95R2ProducerData`.

The statement has existential constants for the realized input. The explicit
`Delta^4 · Delta` scalar is absorbed into the leading constant, while the outer target
tuple-count and monomial-count powers are collected into the exponent constant of the
displayed `|F|^O(m+k+Delta+log d)` factor.
-/
theorem sizeProductBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    lemma95SizeProductBound input.input data.toR2Data.composition := by
  unfold lemma95SizeProductBound
  change ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ((data.composition.outer.params.size * data.composition.inner.params.size : ℕ) : ℝ) ≤
      C *
        (((input.input.tupleCount +
          input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
        Real.rpow (input.input.source.rm.fieldCard : ℝ)
          (c * ((input.input.source.rm.dimension + input.input.tupleArity + input.input.Delta +
            Nat.clog 2 (input.input.source.rm.encodingDegree + 2) : ℕ) : ℝ)) *
        Real.rpow (input.input.subfieldKCard : ℝ)
          (2 * (input.input.source.rm.dimension : ℝ))
  obtain ⟨Craw, cOuter, cInner, hCraw, hcOuter, hcInner, hprod⟩ :=
    data.sizeProductPaperRawBound
  let F : ℝ := (input.input.source.rm.fieldCard : ℝ)
  let Kpow : ℝ :=
    Real.rpow (input.input.subfieldKCard : ℝ)
      (2 * (input.input.source.rm.dimension : ℝ))
  let S : ℝ :=
    ((input.input.source.rm.dimension + input.input.tupleArity + input.input.Delta +
      Nat.clog 2 (input.input.source.rm.encodingDegree + 2) : ℕ) : ℝ)
  let n : ℕ := data.composition.outer.target.dimension + 1
  let M : ℝ :=
    (Nat.choose
      (data.composition.outer.target.dimension + data.composition.outer.target.encodingDegree)
      data.composition.outer.target.dimension : ℝ)
  let E : ℝ := cOuter + (n : ℝ) + cInner * M
  let DeltaR : ℝ := (input.input.Delta : ℝ)
  let Cfinal : ℝ := Craw * DeltaR ^ (4 : ℕ) * DeltaR
  refine ⟨Cfinal, E, ?_, ?_, ?_⟩
  · have hDelta_pos : 0 < DeltaR := by
      dsimp [DeltaR]
      exact_mod_cast input.input.Delta_pos
    dsimp [Cfinal]
    positivity
  · dsimp [E, M]
    positivity
  · have hFgt : 1 < F := by
      dsimp [F]
      exact_mod_cast input.input.source.rm.one_lt_fieldCard
    have hFpos : 0 < F := zero_lt_one.trans hFgt
    have hFone : 1 ≤ F := le_of_lt hFgt
    have hKpow_nonneg : 0 ≤ Kpow := by
      dsimp [Kpow]
      positivity
    have hSone : 1 ≤ S := by
      dsimp [S]
      exact_mod_cast (by
        have hDelta := input.input.Delta_pos
        omega)
    have hEnonneg : 0 ≤ E := by
      dsimp [E, M]
      positivity
    have hEle : E ≤ E * S := by
      calc
        E = E * 1 := by ring
        _ ≤ E * S := mul_le_mul_of_nonneg_left hSone hEnonneg
    have hFmono : Real.rpow F E ≤ Real.rpow F (E * S) :=
      Real.rpow_le_rpow_of_exponent_le hFone hEle
    have hFcollect :
        Real.rpow F cOuter * F ^ n * Real.rpow F (cInner * M) =
          Real.rpow F E := by
      have hFn : F ^ n = Real.rpow F (n : ℝ) :=
        (Real.rpow_natCast F n).symm
      have hAdd₁ :
          Real.rpow F cOuter * Real.rpow F (n : ℝ) =
            Real.rpow F (cOuter + (n : ℝ)) :=
        (Real.rpow_add hFpos cOuter (n : ℝ)).symm
      have hAdd₂ :
          Real.rpow F (cOuter + (n : ℝ)) * Real.rpow F (cInner * M) =
            Real.rpow F ((cOuter + (n : ℝ)) + cInner * M) :=
        (Real.rpow_add hFpos (cOuter + (n : ℝ)) (cInner * M)).symm
      calc
        Real.rpow F cOuter * F ^ n * Real.rpow F (cInner * M)
            = Real.rpow F cOuter * Real.rpow F (n : ℝ) *
                Real.rpow F (cInner * M) := by
              rw [hFn]
        _ = Real.rpow F (cOuter + (n : ℝ)) * Real.rpow F (cInner * M) := by
              rw [hAdd₁]
        _ = Real.rpow F ((cOuter + (n : ℝ)) + cInner * M) := by
              rw [hAdd₂]
        _ = Real.rpow F E := by
              rfl
    have hprod' :
        ((data.composition.outer.params.size * data.composition.inner.params.size : ℕ) : ℝ) ≤
          Craw *
            (((input.input.tupleCount +
              input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
            Real.rpow F cOuter *
            Kpow *
            DeltaR ^ (4 : ℕ) *
            F ^ n *
            Real.rpow F (cInner * M) *
            DeltaR := by
      simpa [Lemma95R2ProducerData.toR2Data, F, Kpow, DeltaR, n, M,
        data.innerInput_Delta_eq_input] using hprod
    calc
      ((data.composition.outer.params.size * data.composition.inner.params.size : ℕ) : ℝ)
          ≤ Craw *
            (((input.input.tupleCount +
              input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
            Real.rpow F cOuter *
            Kpow *
            DeltaR ^ (4 : ℕ) *
            F ^ n *
            Real.rpow F (cInner * M) *
            DeltaR := hprod'
      _ = Cfinal *
            (((input.input.tupleCount +
              input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
            (Real.rpow F cOuter * F ^ n * Real.rpow F (cInner * M)) *
            Kpow := by
            dsimp [Cfinal]
            ring
      _ = Cfinal *
            (((input.input.tupleCount +
              input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
            Real.rpow F E *
            Kpow := by
            rw [hFcollect]
      _ ≤ Cfinal *
            (((input.input.tupleCount +
              input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
            Real.rpow F (E * S) *
            Kpow := by
            have hprefix_nonneg :
                0 ≤ Cfinal *
                  (((input.input.tupleCount +
                    input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) := by
              positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hFmono hprefix_nonneg) hKpow_nonneg
      _ =
          Cfinal *
            (((input.input.tupleCount +
              input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
            Real.rpow (input.input.source.rm.fieldCard : ℝ)
              (E * ((input.input.source.rm.dimension + input.input.tupleArity +
                input.input.Delta +
                Nat.clog 2 (input.input.source.rm.encodingDegree + 2) : ℕ) : ℝ)) *
            Real.rpow (input.input.subfieldKCard : ℝ)
              (2 * (input.input.source.rm.dimension : ℝ)) := by
            simp [F, S, Kpow]

/--
The §18-composed algorithm satisfies the raw §9.5 size bound in paper notation.

This adds the proven §18 structural inequality `size ≤ size_out * size_in` on top of
`sizeProductPaperRawBound`.
-/
theorem composedSizePaperRawBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ∃ C cOuter cInner : ℝ, 0 < C ∧ 0 ≤ cOuter ∧ 0 ≤ cInner ∧
      ((data.toR2Data.composed.algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) *
          (input.input.source.rm.fieldCard : ℝ) ^
            (data.toR2Data.composition.outer.target.dimension + 1) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (cInner *
              (Nat.choose
                (data.toR2Data.composition.outer.target.dimension +
                  data.toR2Data.composition.outer.target.encodingDegree)
                data.toR2Data.composition.outer.target.dimension : ℝ)) *
          (input.input.Delta : ℝ) := by
  obtain ⟨C, cOuter, cInner, hC, hcOuter, hcInner, hprod⟩ :=
    data.sizeProductPaperRawBound
  refine ⟨C, cOuter, cInner, hC, hcOuter, hcInner, ?_⟩
  refine (show
      ((data.toR2Data.composed.algorithm.params.size : ℕ) : ℝ) ≤
        ((data.toR2Data.composition.outer.params.size *
          data.toR2Data.composition.inner.params.size : ℕ) : ℝ) by
      exact_mod_cast data.toR2Data.composed.size_le).trans ?_
  simpa [data.innerInput_Delta_eq_input] using hprod

/-- The §18-composed algorithm satisfies the final §9.5 size bound. -/
theorem composedSizeBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((data.toR2Data.composed.algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.input.tupleCount +
            input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.rm.fieldCard : ℝ)
            (c * ((input.input.source.rm.dimension + input.input.tupleArity +
              input.input.Delta +
              Nat.clog 2 (input.input.source.rm.encodingDegree + 2) : ℕ) : ℝ)) *
          Real.rpow (input.input.subfieldKCard : ℝ)
            (2 * (input.input.source.rm.dimension : ℝ)) := by
  obtain ⟨C, c, hC, hc, hprod⟩ := data.sizeProductBound
  refine ⟨C, c, hC, hc, ?_⟩
  refine (show
      ((data.toR2Data.composed.algorithm.params.size : ℕ) : ℝ) ≤
        ((data.toR2Data.composition.outer.params.size *
          data.toR2Data.composition.inner.params.size : ℕ) : ℝ) by
      exact_mod_cast data.toR2Data.composed.size_le).trans hprod

/--
The §9.5 R1 block-product bound, proved from the §9.3/§9.4 outputs.

This is the paper's block-size multiplication
`degleft_out · block_in ≤ Delta^O(1) · k · log |L|`: the outer factor is the
§9.3 degree `T(Delta)^4`, the inner factor is Lemma 9.4's block bound at
the concrete arity `T(Delta)^4 · k + 3`, and `T(Delta) = O(Delta)` comes from
the right-degree-reduction profile.
-/
theorem blockProductBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    lemma95BlockProductBound input.input data.toR2Data.composition := by
  unfold lemma95BlockProductBound
  change ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ((data.composition.outer.params.degLeft * data.composition.inner.params.block : ℕ) : ℝ) ≤
      C * Real.rpow (input.input.Delta : ℝ) c * (input.input.tupleArity : ℝ) *
        PCP.logNatSize input.input.source.subfieldCard
  rw [data.composition_outer_degLeft_eq_input_T_four]
  obtain ⟨Cblock, hCblock, hblock⟩ := data.innerOutput.block_bound
  obtain ⟨CT, hCT, hTle⟩ :=
    degRight_helper family.toRightDegreeReductionProfile input.input.Delta input.input.Delta_pos
  have hblockComp :
      ((data.composition.inner.params.block : ℕ) : ℝ) ≤
        Cblock *
          (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
              input.input.tupleArity + 2 + 1 : ℕ) : ℝ)) *
            PCP.logNatSize input.input.source.subfieldCard := by
    rw [data.composition_inner_eq]
    simpa [data.innerInput_tupleArity_eq_input_T_four_formula, data.inner_subfield_eq]
      using hblock
  exact lemma95_block_product_bridge
    (family.toRightDegreeReductionProfile.T input.input.Delta)
    input.input.tupleArity input.input.Delta data.composition.inner.params.block
    input.input.source.subfieldCard Cblock CT hCblock hCT input.input.one_le_tupleArity
    input.input.Delta_pos hTle hblockComp

/--
The §18-composed algorithm satisfies the final §9.5 block bound.

This is the paper step `block ≤ degleft_out * block_in` followed by the proven block
absorption.
-/
theorem composedBlockBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((data.toR2Data.composed.algorithm.params.block : ℕ) : ℝ) ≤
        C * Real.rpow (input.input.Delta : ℝ) c * (input.input.tupleArity : ℝ) *
          PCP.logNatSize input.input.source.subfieldCard := by
  obtain ⟨C, c, hC, hc, hprod⟩ := data.blockProductBound
  refine ⟨C, c, hC, hc, ?_⟩
  refine (show
      ((data.toR2Data.composed.algorithm.params.block : ℕ) : ℝ) ≤
        ((data.toR2Data.composition.outer.params.degLeft *
          data.toR2Data.composition.inner.params.block : ℕ) : ℝ) by
      exact_mod_cast data.toR2Data.composed.block_le).trans hprod

/--
The §9.5 right-degree multiplication over the §9.3/§9.4 outputs of `Lemma95R2ProducerData`.

The conclusion keeps the §9.4 inner `Delta` visible; `degRightProductBound` absorbs it into
the final `Delta^O(1)` bound using the common-`Delta` alignment.
-/
theorem degRightProductBound_with_innerDelta
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((data.composition.outer.params.degRight *
          data.composition.inner.params.degRight : ℕ) : ℝ) ≤
        C * Real.rpow (input.input.Delta : ℝ) c * (data.innerInput.Delta : ℝ) := by
  rw [data.composition_outer_degRight_eq_input_T_sq]
  obtain ⟨Cinner, hCinner, hinner⟩ := data.innerOutput.degRight_bound
  obtain ⟨CT, hCT, hTle⟩ :=
    degRight_helper family.toRightDegreeReductionProfile input.input.Delta input.input.Delta_pos
  have hinnerComp :
      ((data.composition.inner.params.degRight : ℕ) : ℝ) ≤
        Cinner * (data.innerInput.Delta : ℝ) := by
    rw [data.composition_inner_eq]
    exact hinner
  exact lemma95_degRight_product_bridge
    (family.toRightDegreeReductionProfile.T input.input.Delta) input.input.Delta
    data.innerInput.Delta data.composition.inner.params.degRight CT Cinner
    hCT hCinner hTle hinnerComp

/--
The §18-composed algorithm satisfies the raw §9.5 right-degree bound with the
§9.4 inner `Delta` still visible.
-/
theorem composedDegRightBound_with_innerDelta
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((data.toR2Data.composed.algorithm.params.degRight : ℕ) : ℝ) ≤
        C * Real.rpow (input.input.Delta : ℝ) c * (data.innerInput.Delta : ℝ) := by
  obtain ⟨C, c, hC, hc, hprod⟩ := data.degRightProductBound_with_innerDelta
  refine ⟨C, c, hC, hc, ?_⟩
  refine (show
      ((data.toR2Data.composed.algorithm.params.degRight : ℕ) : ℝ) ≤
        ((data.composition.outer.params.degRight *
          data.composition.inner.params.degRight : ℕ) : ℝ) by
      simpa [Lemma95R2ProducerData.toR2Data] using
        (Nat.cast_le.2 data.toR2Data.composed.degRight_le : (((data.toR2Data.composed.algorithm.params.degRight : ℕ) : ℝ) ≤
          ((data.toR2Data.composition.outer.params.degRight *
            data.toR2Data.composition.inner.params.degRight : ℕ) : ℝ)))).trans hprod

/--
The final §9.5 right-degree product bound.

The paper invokes the §9.4 inner construction with the same `Delta` as the outer Lemma 9.3
construction, so the raw product bound with visible `innerDelta` absorbs to
`Delta^O(1)`.
-/
theorem degRightProductBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    lemma95DegRightProductBound input.input data.toR2Data.composition := by
  unfold lemma95DegRightProductBound
  change ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ((data.composition.outer.params.degRight *
        data.composition.inner.params.degRight : ℕ) : ℝ) ≤
      C * Real.rpow (input.input.Delta : ℝ) c
  obtain ⟨C, c, hC, hc, hprod⟩ := data.degRightProductBound_with_innerDelta
  refine ⟨C, c + 1, hC, add_nonneg hc zero_le_one, ?_⟩
  have hDelta_pos : (0 : ℝ) < (input.input.Delta : ℝ) := by
    exact_mod_cast input.input.Delta_pos
  have hprod' :
      ((data.composition.outer.params.degRight *
          data.composition.inner.params.degRight : ℕ) : ℝ) ≤
        C * Real.rpow (input.input.Delta : ℝ) c * (input.input.Delta : ℝ) := by
    simpa [data.innerInput_Delta_eq_input] using hprod
  have hpow :
      Real.rpow (input.input.Delta : ℝ) c * (input.input.Delta : ℝ) =
        Real.rpow (input.input.Delta : ℝ) (c + 1) := by
    simpa [mul_comm] using rpow_mul_one (input.input.Delta : ℝ) hDelta_pos c
  calc
    ((data.composition.outer.params.degRight *
        data.composition.inner.params.degRight : ℕ) : ℝ)
        ≤ C * Real.rpow (input.input.Delta : ℝ) c * (input.input.Delta : ℝ) := hprod'
    _ = C * Real.rpow (input.input.Delta : ℝ) (c + 1) := by
        rw [show C * Real.rpow (input.input.Delta : ℝ) c * (input.input.Delta : ℝ) =
            C * (Real.rpow (input.input.Delta : ℝ) c * (input.input.Delta : ℝ)) by ring,
          hpow]

/-- The §18-composed algorithm satisfies the final §9.5 right-degree bound. -/
theorem composedDegRightBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((data.toR2Data.composed.algorithm.params.degRight : ℕ) : ℝ) ≤
        C * Real.rpow (input.input.Delta : ℝ) c := by
  obtain ⟨C, c, hC, hc, hprod⟩ := data.degRightProductBound
  refine ⟨C, c, hC, hc, ?_⟩
  refine (show
      ((data.toR2Data.composed.algorithm.params.degRight : ℕ) : ℝ) ≤
        ((data.toR2Data.composition.outer.params.degRight *
          data.toR2Data.composition.inner.params.degRight : ℕ) : ℝ) by
      exact_mod_cast data.toR2Data.composed.degRight_le).trans hprod

/--
The §9.5 left-degree multiplication over the §9.3/§9.4 outputs of `Lemma95R2ProducerData`.

This is the paper's `degleft_out · degleft_in` multiplication before the absorption
of the inner `Delta` and inner arity into the one-line Lemma 9.5 displayed bound
(`degLeftProductBound`).
-/
theorem degLeftProductBound_with_innerDelta
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ∃ C cDelta cArity : ℝ, 0 < C ∧ 0 ≤ cDelta ∧ 0 ≤ cArity ∧
      ((data.composition.outer.params.degLeft *
          data.composition.inner.params.degLeft : ℕ) : ℝ) ≤
        C * (data.innerInput.Delta : ℝ) * Real.rpow (input.input.Delta : ℝ) cDelta *
          Real.rpow (input.input.source.subfieldCard : ℝ)
            (cArity * (data.innerInput.tupleArity : ℝ)) := by
  rw [data.composition_outer_degLeft_eq_input_T_four]
  obtain ⟨Cinner, cinner, hCinner, hcinner, hinner⟩ := data.innerOutput.degLeft_bound
  obtain ⟨CT, hCT, hTle⟩ :=
    degRight_helper family.toRightDegreeReductionProfile input.input.Delta input.input.Delta_pos
  have hinnerComp :
      ((data.composition.inner.params.degLeft : ℕ) : ℝ) ≤
        Cinner * (data.innerInput.Delta : ℝ) *
          Real.rpow (input.input.source.subfieldCard : ℝ)
            (cinner * (data.innerInput.tupleArity : ℝ)) := by
    rw [data.composition_inner_eq]
    simpa [data.inner_subfield_eq] using hinner
  exact lemma95_degLeft_product_bridge_with_innerDelta
    (family.toRightDegreeReductionProfile.T input.input.Delta) input.input.Delta
    data.innerInput.Delta data.composition.inner.params.degLeft
    input.input.source.subfieldCard data.innerInput.tupleArity CT Cinner cinner
    hCT hCinner hcinner hTle hinnerComp

/--
The same §9.5 left-degree multiplication with the paper's inner arity
`k' = T(Delta)^4 * k + 2 + 1` expanded.
-/
theorem degLeftProductBound_with_paperArity
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ∃ C cDelta cArity : ℝ, 0 < C ∧ 0 ≤ cDelta ∧ 0 ≤ cArity ∧
      ((data.composition.outer.params.degLeft *
          data.composition.inner.params.degLeft : ℕ) : ℝ) ≤
        C * (data.innerInput.Delta : ℝ) * Real.rpow (input.input.Delta : ℝ) cDelta *
          Real.rpow (input.input.source.subfieldCard : ℝ)
            (cArity *
              (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
                    input.input.tupleArity + 2 + 1 : ℕ) : ℝ))) := by
  simpa [data.innerInput_tupleArity_eq_input_T_four_formula]
    using data.degLeftProductBound_with_innerDelta

/--
The same §9.5 left-degree multiplication after the paper's common-`Delta`
alignment for the §9.4 inner invocation.

This absorbs the visible inner `Delta` into the outer `Delta^O(1)` factor, while still
leaving the expanded paper inner arity visible for the final `|L|`-exponent absorption.
-/
theorem degLeftProductBound_with_paperArity_sameDelta
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ∃ C cDelta cArity : ℝ, 0 < C ∧ 0 ≤ cDelta ∧ 0 ≤ cArity ∧
      ((data.composition.outer.params.degLeft *
          data.composition.inner.params.degLeft : ℕ) : ℝ) ≤
        C * Real.rpow (input.input.Delta : ℝ) cDelta *
          Real.rpow (input.input.source.subfieldCard : ℝ)
            (cArity *
              (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
                    input.input.tupleArity + 2 + 1 : ℕ) : ℝ))) := by
  obtain ⟨C, cDelta, cArity, hC, hcDelta, hcArity, hprod⟩ :=
    data.degLeftProductBound_with_paperArity
  refine ⟨C, cDelta + 1, cArity, hC, add_nonneg hcDelta zero_le_one, hcArity, ?_⟩
  have hDelta_pos : (0 : ℝ) < (input.input.Delta : ℝ) := by
    exact_mod_cast input.input.Delta_pos
  have hprod' :
      ((data.composition.outer.params.degLeft *
          data.composition.inner.params.degLeft : ℕ) : ℝ) ≤
        C * (input.input.Delta : ℝ) * Real.rpow (input.input.Delta : ℝ) cDelta *
          Real.rpow (input.input.source.subfieldCard : ℝ)
            (cArity *
              (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
                    input.input.tupleArity + 2 + 1 : ℕ) : ℝ))) := by
    simpa [data.innerInput_Delta_eq_input] using hprod
  have hpow :
      (input.input.Delta : ℝ) * Real.rpow (input.input.Delta : ℝ) cDelta =
        Real.rpow (input.input.Delta : ℝ) (cDelta + 1) :=
    rpow_mul_one (input.input.Delta : ℝ) hDelta_pos cDelta
  calc
    ((data.composition.outer.params.degLeft *
        data.composition.inner.params.degLeft : ℕ) : ℝ)
        ≤ C * (input.input.Delta : ℝ) * Real.rpow (input.input.Delta : ℝ) cDelta *
          Real.rpow (input.input.source.subfieldCard : ℝ)
            (cArity *
              (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
                    input.input.tupleArity + 2 + 1 : ℕ) : ℝ))) := hprod'
    _ = C * Real.rpow (input.input.Delta : ℝ) (cDelta + 1) *
          Real.rpow (input.input.source.subfieldCard : ℝ)
            (cArity *
              (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
                    input.input.tupleArity + 2 + 1 : ℕ) : ℝ))) := by
          rw [show
            C * (input.input.Delta : ℝ) * Real.rpow (input.input.Delta : ℝ) cDelta *
              Real.rpow (input.input.source.subfieldCard : ℝ)
                (cArity *
                  (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
                        input.input.tupleArity + 2 + 1 : ℕ) : ℝ))) =
              C * ((input.input.Delta : ℝ) *
                Real.rpow (input.input.Delta : ℝ) cDelta) *
                  Real.rpow (input.input.source.subfieldCard : ℝ)
                    (cArity *
                      (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
                            input.input.tupleArity + 2 + 1 : ℕ) : ℝ))) by ring,
            hpow]

/--
The final §9.5 left-degree product bound over the §9.3/§9.4 outputs of `Lemma95R2ProducerData`.

This uses the paper's common-`Delta` alignment and the logarithmic absorption
`A · |L|^e ≤ |L|^(e + log A / log |L|)` to bring the product into the displayed
`|L|^(O(k · Delta^c))` shape.
-/
theorem degLeftProductBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    lemma95DegLeftProductBound input.input data.toR2Data.composition := by
  unfold lemma95DegLeftProductBound
  change ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ((data.composition.outer.params.degLeft *
        data.composition.inner.params.degLeft : ℕ) : ℝ) ≤
      Real.rpow (input.input.source.subfieldCard : ℝ)
        (C * (input.input.tupleArity : ℝ) * Real.rpow (input.input.Delta : ℝ) c)
  obtain ⟨C₀, cDelta, cArity, hC₀, _, _, hprod⟩ :=
    data.degLeftProductBound_with_paperArity_sameDelta
  let L : ℝ := (input.input.source.subfieldCard : ℝ)
  let DeltaR : ℝ := (input.input.Delta : ℝ)
  let kR : ℝ := (input.input.tupleArity : ℝ)
  let e : ℝ :=
    cArity *
      (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
            input.input.tupleArity + 2 + 1 : ℕ) : ℝ))
  let A : ℝ := C₀ * Real.rpow DeltaR cDelta
  let Cfinal : ℝ := max 1 ((Real.log A / Real.log L + e) / kR)
  refine ⟨Cfinal, 0, ?_, by norm_num, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_left 1 ((Real.log A / Real.log L + e) / kR))
  · have hDelta_pos : 0 < DeltaR := by
      dsimp [DeltaR]
      exact_mod_cast input.input.Delta_pos
    have hApos : 0 < A := by
      dsimp [A]
      exact mul_pos hC₀ (Real.rpow_pos_of_pos hDelta_pos cDelta)
    have hLgt : 1 < L := by
      dsimp [L]
      exact_mod_cast input.input.source.one_lt_subfieldCard
    have hkpos : 0 < kR := by
      dsimp [kR]
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one input.input.one_le_tupleArity
    have hquot :
        (Real.log A / Real.log L + e) / kR ≤ Cfinal :=
      le_max_right 1 ((Real.log A / Real.log L + e) / kR)
    have hEbase :
        Real.log A / Real.log L + e ≤ Cfinal * kR := by
      calc
        Real.log A / Real.log L + e =
            ((Real.log A / Real.log L + e) / kR) * kR := by
              field_simp [hkpos.ne']
        _ ≤ Cfinal * kR := mul_le_mul_of_nonneg_right hquot (le_of_lt hkpos)
    have hE :
        Real.log A / Real.log L + e ≤
          Cfinal * kR * Real.rpow DeltaR (0 : ℝ) := by
      simpa using hEbase
    have habsorb :
        A * Real.rpow L e ≤
          Real.rpow L (Cfinal * kR * Real.rpow DeltaR (0 : ℝ)) :=
      scalar_mul_rpow_le_rpow_of_log_div_add_le (A := A) (L := L) (e := e)
        (E := Cfinal * kR * Real.rpow DeltaR (0 : ℝ)) hApos hLgt hE
    calc
      ((data.composition.outer.params.degLeft *
          data.composition.inner.params.degLeft : ℕ) : ℝ)
          ≤ A * Real.rpow L e := by
            simpa [A, e, L, DeltaR] using hprod
      _ ≤ Real.rpow L (Cfinal * kR * Real.rpow DeltaR (0 : ℝ)) := habsorb
      _ = Real.rpow (input.input.source.subfieldCard : ℝ)
          (Cfinal * (input.input.tupleArity : ℝ) *
            Real.rpow (input.input.Delta : ℝ) (0 : ℝ)) := by
            simp [L, kR, DeltaR]

/--
The §18-composed algorithm satisfies the raw §9.5 left-degree bound with the
paper inner arity `k' = T(Delta)^4 * k + 2 + 1` expanded.
-/
theorem composedDegLeftBound_with_paperArity
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ∃ C cDelta cArity : ℝ, 0 < C ∧ 0 ≤ cDelta ∧ 0 ≤ cArity ∧
      ((data.toR2Data.composed.algorithm.params.degLeft : ℕ) : ℝ) ≤
        C * (data.innerInput.Delta : ℝ) * Real.rpow (input.input.Delta : ℝ) cDelta *
          Real.rpow (input.input.source.subfieldCard : ℝ)
            (cArity *
              (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
                    input.input.tupleArity + 2 + 1 : ℕ) : ℝ))) := by
  obtain ⟨C, cDelta, cArity, hC, hcDelta, hcArity, hprod⟩ :=
    data.degLeftProductBound_with_paperArity
  refine ⟨C, cDelta, cArity, hC, hcDelta, hcArity, ?_⟩
  refine (show
      ((data.toR2Data.composed.algorithm.params.degLeft : ℕ) : ℝ) ≤
        ((data.composition.outer.params.degLeft *
          data.composition.inner.params.degLeft : ℕ) : ℝ) by
      simpa [Lemma95R2ProducerData.toR2Data] using
        (Nat.cast_le.2 data.toR2Data.composed.degLeft_le : (((data.toR2Data.composed.algorithm.params.degLeft : ℕ) : ℝ) ≤
          ((data.toR2Data.composition.outer.params.degLeft *
            data.toR2Data.composition.inner.params.degLeft : ℕ) : ℝ)))).trans hprod

/--
The §18-composed algorithm satisfies the same left-degree estimate after the
common-`Delta` alignment.
-/
theorem composedDegLeftBound_with_paperArity_sameDelta
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ∃ C cDelta cArity : ℝ, 0 < C ∧ 0 ≤ cDelta ∧ 0 ≤ cArity ∧
      ((data.toR2Data.composed.algorithm.params.degLeft : ℕ) : ℝ) ≤
        C * Real.rpow (input.input.Delta : ℝ) cDelta *
          Real.rpow (input.input.source.subfieldCard : ℝ)
            (cArity *
              (((family.toRightDegreeReductionProfile.T input.input.Delta ^ (4 : ℕ) *
                    input.input.tupleArity + 2 + 1 : ℕ) : ℝ))) := by
  obtain ⟨C, cDelta, cArity, hC, hcDelta, hcArity, hprod⟩ :=
    data.degLeftProductBound_with_paperArity_sameDelta
  refine ⟨C, cDelta, cArity, hC, hcDelta, hcArity, ?_⟩
  refine (show
      ((data.toR2Data.composed.algorithm.params.degLeft : ℕ) : ℝ) ≤
        ((data.composition.outer.params.degLeft *
          data.composition.inner.params.degLeft : ℕ) : ℝ) by
      simpa [Lemma95R2ProducerData.toR2Data] using
        (Nat.cast_le.2 data.toR2Data.composed.degLeft_le : (((data.toR2Data.composed.algorithm.params.degLeft : ℕ) : ℝ) ≤
          ((data.toR2Data.composition.outer.params.degLeft *
            data.toR2Data.composition.inner.params.degLeft : ℕ) : ℝ)))).trans hprod

/-- The §18-composed algorithm satisfies the final §9.5 left-degree bound. -/
theorem composedDegLeftBound
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma95R2ProducerData family input) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((data.toR2Data.composed.algorithm.params.degLeft : ℕ) : ℝ) ≤
        Real.rpow (input.input.source.subfieldCard : ℝ)
          (C * (input.input.tupleArity : ℝ) * Real.rpow (input.input.Delta : ℝ) c) := by
  obtain ⟨C, c, hC, hc, hprod⟩ := data.degLeftProductBound
  refine ⟨C, c, hC, hc, ?_⟩
  refine (show
      ((data.toR2Data.composed.algorithm.params.degLeft : ℕ) : ℝ) ≤
        ((data.toR2Data.composition.outer.params.degLeft *
          data.toR2Data.composition.inner.params.degLeft : ℕ) : ℝ) by
      exact_mod_cast data.toR2Data.composed.degLeft_le).trans hprod

end Lemma95R2ProducerData

/--
The R1 datum over `Lemma95R2ProducerData`.

The only field is the source-domain identity. The source/arity/count identities follow from
the alignment equalities of the R2 data, the size/block/degree product bounds follow from the
§9.3/§9.4 outputs, and the final `δ_min` absorption is `Lemma95R2ProducerData.deltaMinBound`.
-/
structure Lemma95R1ProducerData
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (r2 : Lemma95R2ProducerData family input) where
  algorithm_sourceDomain_eq : r2.toR2Data.composed.algorithm.sourceDomain = input.input.sourceDomain

namespace Lemma95R1ProducerData

/-- Forget the §9.3/§9.4 construction outputs and retain the R1 matching datum
(`Lemma95R1Data`) used by the §9.5 assembly. -/
def toR1Data
    {family : BipartiteExpanderFamily}
    {input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    {r2 : Lemma95R2ProducerData family input}
    (data : Lemma95R1ProducerData family input r2) :
    Lemma95R1Data family input.input r2.toR2Data where
  algorithm_sourceDomain_eq := data.algorithm_sourceDomain_eq
  source_eq := by
    change r2.composition.outerDiamond = input.input.source
    exact r2.composition_outerDiamond_eq
  tupleArity_eq := by
    change r2.composition.outer.tupleArity = input.input.tupleArity
    exact r2.composition_outer_tupleArity_eq_input
  tupleCount_eq := by
    change r2.composition.outer.tupleCount = input.input.tupleCount
    exact r2.composition_outer_tupleCount_eq_input
  rightAlphabet_card_eq := by
    change @Fintype.card r2.composition.inner.uniformStructure.SigmaB.Decoded inferInstance =
      input.input.source.subfieldCard
    rw [r2.composition_inner_eq, r2.innerOutput.rightAlphabet_card_eq, r2.inner_subfield_eq]
  size_bound := r2.sizeProductBound
  block_bound := r2.blockProductBound
  degLeft_bound := r2.degLeftProductBound
  degRight_bound := r2.degRightProductBound
  deltaMin_bound := r2.deltaMinBound

end Lemma95R1ProducerData

end

end
end PCP.MRTwoQuery
