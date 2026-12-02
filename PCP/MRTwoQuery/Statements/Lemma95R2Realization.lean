import PCP.MRTwoQuery.Statements.Lemma95R2Base

/-!
# Lemma 9.5, R2: code domains, codewords, and value transports

The RM-Hadamard code-domain realization `Lemma95R2RMHadCodeDomainRealization` of the §9.5
composition geometry ("R2") of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error": the
Reed–Muller ⋄ Hadamard code domains of the §9.4 inner and the composed §9.5 sources, the §15
transports `messageTransport` (outer source message to composed message) and
`innerMsgToOuterTarget` (inner message to outer target message), the Reed–Muller (RM) polynomials
selected by decoded and encoded messages and their evaluation laws, the outer assignments given
by the §9.3 RM-RR (Reed–Muller right reader) completeness theorem, and the §18 inner codewords.
This file is one of the modules re-exported by `PCP.MRTwoQuery.Statements.Core`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
namespace Lemma95R2RMHadCodeDomainRealization

/-- The two-degree RM-Hadamard code domain `codeInnerDomWithDegree2 d d' w` (over `F^w × L^τ`,
`w` the outer target dimension) of the §9.4 inner source. -/
noncomputable def innerCodeDomain
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    FunctionDomain := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  exact
    ConcreteInnerRMHad.codeInnerDomWithDegree2
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
      composition.outer.target.dimension
      composition.inner.source.rm.encodingDegree_le_decodingDegree
      realization.vecOf

/-- The two-degree RM-Hadamard code domain `codeInnerDomWithDegree2 d d' m` (over `F^m × L^τ`,
`m` the outer source dimension) of the composed §9.5 source. -/
noncomputable def composedCodeDomain
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    FunctionDomain := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  exact
    ConcreteInnerRMHad.codeInnerDomWithDegree2
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
      composition.outer.source.dimension
      input.input.source.rm.encodingDegree_le_decodingDegree
      realization.vecOf

/-- An outer-source decoded message as a decoded element of the single-degree domain
`rmCodeDomWithDegree d' w`. The realization field `outerSourceDomain_eq_rmCode` gives the
two-degree `reedMullerFunctionDomain F w d d'`; its decoded set (`{deg ≤ d'}`) coincides with that
of the single-degree code domain used by the degree-`d'` transport lemmas, so only the decoded
sets are matched here. -/
noncomputable def outerSourceCodeDecoded
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fout : composition.outer.sourceDomain.Decoded) :
    (let := realization.fieldF; let := realization.fintypeF; let := realization.decEqF
      (ConcreteInnerRMHad.rmCodeDomWithDegree
        (F := realization.F) input.input.source.rm.decodingDegree
        composition.outer.source.dimension).Decoded) := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact
    reedMuller_to_rmCode_decodedEquiv realization.F
      input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
      composition.outer.source.dimension
      input.input.source.rm.encodingDegree_le_decodingDegree
      (FunctionDomain.decodedEquivOfEq realization.outerSourceDomain_eq_rmCode fout)

/-- `outerSourceCodeDecoded fout` has the same values as the transport of `fout` along
`outerSourceDomain_eq_rmCode`. -/
theorem outerSourceCodeDecoded_apply
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fout : composition.outer.sourceDomain.Decoded)
    (x : Fin composition.outer.source.dimension → realization.F) :
    (realization.outerSourceCodeDecoded fout).1 x =
      (FunctionDomain.decodedEquivOfEq realization.outerSourceDomain_eq_rmCode fout).1 x := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  rfl

/-- An outer-target decoded message as a decoded element of the single-degree domain
`rmCodeDomWithDegree d' w`, matching the two-degree `outerTargetDomain_eq_rmCode` with the
degree-`d'` transport lemmas. -/
noncomputable def outerTargetCodeDecoded
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (target : composition.outer.targetDomain.Decoded) :
    (let := realization.fieldF; let := realization.fintypeF; let := realization.decEqF
      (ConcreteInnerRMHad.rmCodeDomWithDegree
        (F := realization.F) composition.inner.source.rm.decodingDegree
        composition.outer.target.dimension).Decoded) := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact
    reedMuller_to_rmCode_decodedEquiv realization.F
      composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
      composition.outer.target.dimension
      composition.inner.source.rm.encodingDegree_le_decodingDegree
      (FunctionDomain.decodedEquivOfEq realization.outerTargetDomain_eq_rmCode target)

/-- `outerTargetCodeDecoded target` has the same values as the transport of `target` along
`outerTargetDomain_eq_rmCode`. -/
theorem outerTargetCodeDecoded_apply
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (target : composition.outer.targetDomain.Decoded)
    (p : Fin composition.outer.target.dimension → realization.F) :
    (realization.outerTargetCodeDecoded target).1 p =
      (FunctionDomain.decodedEquivOfEq realization.outerTargetDomain_eq_rmCode target).1 p := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  rfl

/-- The agreement constant of the BAD₂ distance property of the §9.4 inner source code domain
(`innerCodeRelativeDistanceConstWithDegree` at the inner decoding degree). -/
noncomputable def innerAgreementConstant
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) : ℝ := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  exact
    ConcreteInnerRMHad.innerCodeRelativeDistanceConstWithDegree realization.F realization.L
      composition.inner.source.rm.decodingDegree

/-- `innerAgreementConstant` is nonnegative. -/
theorem innerAgreementConstant_nonneg
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    0 ≤ realization.innerAgreementConstant := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  unfold innerAgreementConstant
  exact
    ConcreteInnerRMHad.innerCodeRelativeDistanceConstWithDegree_nonneg
      (F := realization.F) (L := realization.L) composition.inner.source.rm.decodingDegree

/-- The composed §9.5 source domain is the RM-Hadamard code domain `composedCodeDomain`. -/
theorem input_sourceDomain_eq_code
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    input.input.sourceDomain = realization.composedCodeDomain := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  change input.input.sourceDomain =
    ConcreteInnerRMHad.codeInnerDomWithDegree2
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
      composition.outer.source.dimension
      input.input.source.rm.encodingDegree_le_decodingDegree
      realization.vecOf
  rw [← realization.composedDomain_eq_input, realization.composedDomain_eq_code]

/-- The §9.4 inner source domain is the RM-Hadamard code domain `innerCodeDomain`. -/
theorem inner_sourceDomain_eq_code
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    composition.inner.sourceDomain = realization.innerCodeDomain := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  change composition.inner.sourceDomain =
    ConcreteInnerRMHad.codeInnerDomWithDegree2
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
      composition.outer.target.dimension
      composition.inner.source.rm.encodingDegree_le_decodingDegree
      realization.vecOf
  exact realization.innerSourceDomain_eq_code

/-- The §15 map `messageTransport`: an outer RM decoded message, transported into the composed
RM-Hadamard source domain. -/
noncomputable def concreteMessageTransport
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    composition.outer.sourceDomain.Decoded → realization.composedDomain.Decoded := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  intro fout
  let foutCode :
      (ConcreteInnerRMHad.rmCodeDomWithDegree
        (F := realization.F) input.input.source.rm.decodingDegree
        composition.outer.source.dimension).Decoded :=
    realization.outerSourceCodeDecoded fout
  let transported :
      (ConcreteInnerRMHad.codeInnerDomWithDegree
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        input.input.source.rm.decodingDegree composition.outer.source.dimension
        realization.vecOf).Decoded :=
    ConcreteInnerRMHad.messageTransportDecodedWithDegree
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      input.input.source.rm.decodingDegree composition.outer.source.dimension
      realization.vecOf foutCode
  exact (FunctionDomain.decodedEquivOfEq realization.composedDomain_eq_code).symm
    (ConcreteInnerRMHad.codeInnerDomWithDegree2_decodedEquiv
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
      composition.outer.source.dimension
      input.input.source.rm.encodingDegree_le_decodingDegree
      realization.vecOf transported)

/-- Transported to the composed code domain `composedCodeDomain`, `concreteMessageTransport` is the
degree-restricted RM-Hadamard concatenation. -/
theorem concreteMessageTransport_eq_code
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fout : composition.outer.sourceDomain.Decoded) : by
    letI := realization.fieldF
    letI := realization.fieldL
    letI := realization.fintypeF
    letI := realization.fintypeL
    letI := realization.decEqF
    letI := realization.decEqL
    exact
      FunctionDomain.decodedEquivOfEq realization.composedDomain_eq_code
        (realization.concreteMessageTransport fout) =
      ConcreteInnerRMHad.codeInnerDomWithDegree2_decodedEquiv
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
        composition.outer.source.dimension
        input.input.source.rm.encodingDegree_le_decodingDegree
        realization.vecOf
        (ConcreteInnerRMHad.messageTransportDecodedWithDegree
          (F := realization.F) (L := realization.L)
          (τ := composition.inner.source.extensionDegree)
          input.input.source.rm.decodingDegree composition.outer.source.dimension
          realization.vecOf
          (realization.outerSourceCodeDecoded fout)) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  unfold concreteMessageTransport
  simp

/-- If the outer decoded message is the RM codeword of `P`, the §15 `messageTransport` is the
RM-Hadamard codeword of `P`. -/
theorem concreteMessageTransport_of_rmCodeDecoded
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fout : composition.outer.sourceDomain.Decoded) : by
    letI := realization.fieldF
    letI := realization.fieldL
    letI := realization.fintypeF
    letI := realization.fintypeL
    letI := realization.decEqF
    letI := realization.decEqL
    exact
      ∀ (P : MvPolynomial (Fin composition.outer.source.dimension) realization.F)
        (hPdeg : P.totalDegree ≤ input.input.source.rm.decodingDegree),
        realization.outerSourceCodeDecoded fout =
            ConcreteInnerRMHad.rmCodeDecodedWithDegree
              (F := realization.F) input.input.source.rm.decodingDegree
              composition.outer.source.dimension P hPdeg →
          FunctionDomain.decodedEquivOfEq realization.composedDomain_eq_code
              (realization.concreteMessageTransport fout) =
            ConcreteInnerRMHad.codeInnerDomWithDegree2_decodedEquiv
              (F := realization.F) (L := realization.L)
              (τ := composition.inner.source.extensionDegree)
              input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
              composition.outer.source.dimension
              input.input.source.rm.encodingDegree_le_decodingDegree
              realization.vecOf
              (ConcreteInnerRMHad.codeTransportDecodedWithDegree
                (F := realization.F) (L := realization.L)
                (τ := composition.inner.source.extensionDegree)
                input.input.source.rm.decodingDegree composition.outer.source.dimension
                realization.vecOf P hPdeg) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  intro P hPdeg hfout
  rw [realization.concreteMessageTransport_eq_code, hfout]
  congr 1
  exact
    ConcreteInnerRMHad.messageTransportDecodedWithDegree_rmCodeDecoded
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      input.input.source.rm.decodingDegree composition.outer.source.dimension realization.vecOf
      P hPdeg

/-- The §15 map `innerMsgToOuterTarget`: the outer-target RM codeword underlying an inner
RM-Hadamard decoded message. -/
noncomputable def concreteInnerMsgToOuterTarget
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    composition.inner.sourceDomain.Decoded → composition.outer.targetDomain.Decoded := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  intro fin
  let finCode :
      (ConcreteInnerRMHad.codeInnerDomWithDegree
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        composition.inner.source.rm.decodingDegree composition.outer.target.dimension
        realization.vecOf).Decoded :=
    FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin
  let targetCode :
      (ConcreteInnerRMHad.rmCodeDomWithDegree
        (F := realization.F) composition.inner.source.rm.decodingDegree
        composition.outer.target.dimension).Decoded :=
    ConcreteInnerRMHad.innerMsgToOuterTargetDecodedWithDegree
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.decodingDegree composition.outer.target.dimension
      realization.vecOf finCode
  exact (FunctionDomain.decodedEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
    ((reedMuller_to_rmCode_decodedEquiv realization.F
        composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
        composition.outer.target.dimension
        composition.inner.source.rm.encodingDegree_le_decodingDegree).symm targetCode)

/-- Transported to the outer-target RM code domain, `concreteInnerMsgToOuterTarget fin` is
`innerMsgToOuterTargetDecodedWithDegree` applied to `fin` transported to `innerCodeDomain`. -/
theorem concreteInnerMsgToOuterTarget_eq_code
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : composition.inner.sourceDomain.Decoded) : by
    letI := realization.fieldF
    letI := realization.fieldL
    letI := realization.fintypeF
    letI := realization.fintypeL
    letI := realization.decEqF
    letI := realization.decEqL
    exact
      FunctionDomain.decodedEquivOfEq realization.outerTargetDomain_eq_rmCode
        (realization.concreteInnerMsgToOuterTarget fin) =
      (reedMuller_to_rmCode_decodedEquiv realization.F
          composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
          composition.outer.target.dimension
          composition.inner.source.rm.encodingDegree_le_decodingDegree).symm
        (ConcreteInnerRMHad.innerMsgToOuterTargetDecodedWithDegree
          (F := realization.F) (L := realization.L)
          (τ := composition.inner.source.extensionDegree)
          composition.inner.source.rm.decodingDegree composition.outer.target.dimension
          realization.vecOf
          (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin)) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  unfold concreteInnerMsgToOuterTarget
  simp

/-- If the inner decoded message is the RM-Hadamard codeword of `P`, the §15
`innerMsgToOuterTarget` gives the outer-target RM codeword of `P`. -/
theorem concreteInnerMsgToOuterTarget_of_codeTransportDecoded
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : composition.inner.sourceDomain.Decoded) : by
    letI := realization.fieldF
    letI := realization.fieldL
    letI := realization.fintypeF
    letI := realization.fintypeL
    letI := realization.decEqF
    letI := realization.decEqL
    exact
      ∀ (P : MvPolynomial (Fin composition.outer.target.dimension) realization.F)
        (hPdeg : P.totalDegree ≤ composition.inner.source.rm.decodingDegree),
        FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin =
            ConcreteInnerRMHad.codeTransportDecodedWithDegree
              (F := realization.F) (L := realization.L)
              (τ := composition.inner.source.extensionDegree)
              composition.inner.source.rm.decodingDegree composition.outer.target.dimension
              realization.vecOf P hPdeg →
          FunctionDomain.decodedEquivOfEq realization.outerTargetDomain_eq_rmCode
              (realization.concreteInnerMsgToOuterTarget fin) =
            (reedMuller_to_rmCode_decodedEquiv realization.F
                composition.inner.source.rm.encodingDegree
                composition.inner.source.rm.decodingDegree
                composition.outer.target.dimension
                composition.inner.source.rm.encodingDegree_le_decodingDegree).symm
              (ConcreteInnerRMHad.rmCodeDecodedWithDegree
                (F := realization.F) composition.inner.source.rm.decodingDegree
                composition.outer.target.dimension P hPdeg) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  intro P hPdeg hfin
  rw [realization.concreteInnerMsgToOuterTarget_eq_code, hfin]
  congr 1
  exact
    ConcreteInnerRMHad.innerMsgToOuterTargetDecodedWithDegree_codeTransportDecoded
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.decodingDegree composition.outer.target.dimension
      realization.vecOf realization.vecOf_injective P hPdeg

/-- The RM polynomial of degree `≤ d'` whose evaluation table is a given §9.3 outer-source decoded
message. -/
noncomputable def outerSourceSelectedPolynomial
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fout : composition.outer.sourceDomain.Decoded) :
    (let := realization.fieldF;
      MvPolynomial (Fin composition.outer.source.dimension) realization.F) := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact
    ConcreteInnerRMHad.extractRMPolynomialWithDegree
      (F := realization.F)
      (degree := input.input.source.rm.decodingDegree)
      (w := composition.outer.source.dimension)
      (realization.outerSourceCodeDecoded fout)

/-- The selected outer-source RM polynomial has total degree at most the decoding degree `d'`. -/
theorem outerSourceSelectedPolynomial_degree
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fout : composition.outer.sourceDomain.Decoded) : by
    letI := realization.fieldF
    exact
      (realization.outerSourceSelectedPolynomial fout).totalDegree ≤
        input.input.source.rm.decodingDegree := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  unfold outerSourceSelectedPolynomial
  exact
    ConcreteInnerRMHad.extractRMPolynomialWithDegree_deg
      (F := realization.F)
      (degree := input.input.source.rm.decodingDegree)
      (w := composition.outer.source.dimension)
      (realization.outerSourceCodeDecoded fout)

/-- Evaluating the selected outer-source polynomial gives the value of the transported
outer-source decoded message. -/
theorem outerSourceSelectedPolynomial_eval
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fout : composition.outer.sourceDomain.Decoded)
    (x : Fin composition.outer.source.dimension → realization.F) : by
    letI := realization.fieldF
    exact
      MvPolynomial.eval x (realization.outerSourceSelectedPolynomial fout) =
        (FunctionDomain.decodedEquivOfEq realization.outerSourceDomain_eq_rmCode fout).1 x := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  rw [← realization.outerSourceCodeDecoded_apply fout x]
  let foutCode := realization.outerSourceCodeDecoded fout
  change
    MvPolynomial.eval x (ConcreteInnerRMHad.extractRMPolynomialWithDegree foutCode) =
      foutCode.1 x
  symm
  rw [ConcreteInnerRMHad.extractRMPolynomialWithDegree_eq foutCode]
  rfl

/-- The RM polynomial whose evaluation table is a given §9.3 outer-target decoded message. -/
noncomputable def outerTargetSelectedPolynomial
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (target : composition.outer.targetDomain.Decoded) :
    (let := realization.fieldF;
      MvPolynomial (Fin composition.outer.target.dimension) realization.F) := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact
    ConcreteInnerRMHad.extractRMPolynomialWithDegree
      (F := realization.F)
      (degree := composition.inner.source.rm.decodingDegree)
      (w := composition.outer.target.dimension)
      (realization.outerTargetCodeDecoded target)

/-- The selected outer-target RM polynomial has the §9.4 inner decoding-degree bound. -/
theorem outerTargetSelectedPolynomial_degree
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (target : composition.outer.targetDomain.Decoded) : by
    letI := realization.fieldF
    exact
      (realization.outerTargetSelectedPolynomial target).totalDegree ≤
        composition.inner.source.rm.decodingDegree := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  unfold outerTargetSelectedPolynomial
  exact
    ConcreteInnerRMHad.extractRMPolynomialWithDegree_deg
      (F := realization.F)
      (degree := composition.inner.source.rm.decodingDegree)
      (w := composition.outer.target.dimension)
      (realization.outerTargetCodeDecoded target)

/-- Evaluating the selected outer-target polynomial gives the value of the transported
outer-target decoded message. -/
theorem outerTargetSelectedPolynomial_eval
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (target : composition.outer.targetDomain.Decoded)
    (p : Fin composition.outer.target.dimension → realization.F) : by
    letI := realization.fieldF
    exact
      MvPolynomial.eval p (realization.outerTargetSelectedPolynomial target) =
        (FunctionDomain.decodedEquivOfEq realization.outerTargetDomain_eq_rmCode target).1 p := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  rw [← realization.outerTargetCodeDecoded_apply target p]
  let targetCode := realization.outerTargetCodeDecoded target
  change
    MvPolynomial.eval p (ConcreteInnerRMHad.extractRMPolynomialWithDegree targetCode) =
      targetCode.1 p
  symm
  rw [ConcreteInnerRMHad.extractRMPolynomialWithDegree_eq targetCode]
  rfl

/-- **The outer-target polynomial selected by an encoded message.** Extract the RM polynomial of
degree `≤ encDeg` from an encoded outer-target message. This is the source of the §18
completeness codeword: the paper builds the inner-left codeword from
`proj_{G_out}(a_out, C_{A_out}(a_out), ξ_out) ∈ 𝒟_{1,enc}`, an RM codeword of degree `≤ encDeg`.
The analogue of `outerTargetSelectedPolynomial` at the encoding degree, via the encoded transport
`FunctionDomain.encodedEquivOfEq outerTargetDomain_eq_rmCode`. -/
noncomputable def outerTargetSelectedPolynomialEnc
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (target : composition.outer.targetDomain.Encoded) :
    (let := realization.fieldF;
      MvPolynomial (Fin composition.outer.target.dimension) realization.F) := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact
    rmEncodedExtractPolynomial realization.F
      composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
      composition.outer.target.dimension
      composition.inner.source.rm.encodingDegree_le_decodingDegree
      (FunctionDomain.encodedEquivOfEq realization.outerTargetDomain_eq_rmCode target)

/-- The encoded-selected outer-target RM polynomial has the §9.4 inner encoding-degree bound
(`≤ encDeg`), the degree allowed by the two-degree inner encoded set `{deg ≤ encDeg}`. -/
theorem outerTargetSelectedPolynomialEnc_degree
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (target : composition.outer.targetDomain.Encoded) : by
    letI := realization.fieldF
    exact
      (realization.outerTargetSelectedPolynomialEnc target).totalDegree ≤
        composition.inner.source.rm.encodingDegree := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  unfold outerTargetSelectedPolynomialEnc
  exact
    rmEncodedExtractPolynomial_deg realization.F
      composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
      composition.outer.target.dimension
      composition.inner.source.rm.encodingDegree_le_decodingDegree
      (FunctionDomain.encodedEquivOfEq realization.outerTargetDomain_eq_rmCode target)

/-- Evaluating the encoded-selected outer-target polynomial recovers the transported encoded
outer-target message value. -/
theorem outerTargetSelectedPolynomialEnc_eval
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (target : composition.outer.targetDomain.Encoded)
    (p : Fin composition.outer.target.dimension → realization.F) : by
    letI := realization.fieldF
    exact
      MvPolynomial.eval p (realization.outerTargetSelectedPolynomialEnc target) =
        (FunctionDomain.encodedEquivOfEq realization.outerTargetDomain_eq_rmCode target).1 p := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  unfold outerTargetSelectedPolynomialEnc
  exact
    rmEncodedExtractPolynomial_eval realization.F
      composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
      composition.outer.target.dimension
      composition.inner.source.rm.encodingDegree_le_decodingDegree
      (FunctionDomain.encodedEquivOfEq realization.outerTargetDomain_eq_rmCode target) p

/-- **The encoded and decoded selected polynomials agree pointwise.** The selected polynomial of
an encoded outer-target message `targetEnc` and the selected polynomial of its `encodedToDecoded`
image take the same value at every target point. Both recover the underlying message function
(`encodedToDecoded` preserves `.1`, and `encodedEquivOfEq` commutes with it via
`encodedEquivOfEq_decoded`). With this, the §18 satisfaction and reading arguments, which use the
evaluation lemmas of the decoded `outerTargetSelectedPolynomial`, apply to the encoded codewords. -/
theorem outerTargetSelectedPolynomialEnc_eval_eq_decoded
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (target : composition.outer.targetDomain.Encoded)
    (p : Fin composition.outer.target.dimension → realization.F) : by
    letI := realization.fieldF
    exact
      MvPolynomial.eval p (realization.outerTargetSelectedPolynomialEnc target) =
        MvPolynomial.eval p
          (realization.outerTargetSelectedPolynomial
            (FunctionDomain.encodedToDecoded composition.outer.targetDomain target)) := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  rw [realization.outerTargetSelectedPolynomialEnc_eval target p,
    realization.outerTargetSelectedPolynomial_eval
      (FunctionDomain.encodedToDecoded composition.outer.targetDomain target) p]
  have hbridge :
      FunctionDomain.encodedToDecoded
          (reedMullerFunctionDomain realization.F composition.outer.target.dimension
            composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
            composition.inner.source.rm.encodingDegree_le_decodingDegree)
          (FunctionDomain.encodedEquivOfEq realization.outerTargetDomain_eq_rmCode target) =
        FunctionDomain.decodedEquivOfEq realization.outerTargetDomain_eq_rmCode
          (FunctionDomain.encodedToDecoded composition.outer.targetDomain target) :=
    FunctionDomain.encodedEquivOfEq_decoded realization.outerTargetDomain_eq_rmCode target
  exact congrArg (fun g => g.1 p) hbridge

/-- The RM polynomial selected by a §9.4 inner RM-Hadamard decoded message. -/
noncomputable def innerSourceSelectedPolynomial
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : composition.inner.sourceDomain.Decoded) :
    (let := realization.fieldF;
      MvPolynomial (Fin composition.outer.target.dimension) realization.F) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  exact
    ConcreteInnerRMHad.extractRMHadPolynomialWithDegree
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      (degree := composition.inner.source.rm.decodingDegree)
      (w := composition.outer.target.dimension)
      realization.vecOf
      (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin)

/-- The selected inner RM-Hadamard polynomial has the §9.4 decoding-degree bound. -/
theorem innerSourceSelectedPolynomial_degree
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : composition.inner.sourceDomain.Decoded) : by
    letI := realization.fieldF
    exact
      (realization.innerSourceSelectedPolynomial fin).totalDegree ≤
        composition.inner.source.rm.decodingDegree := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  unfold innerSourceSelectedPolynomial
  exact
    ConcreteInnerRMHad.extractRMHadPolynomialWithDegree_deg
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      (degree := composition.inner.source.rm.decodingDegree)
      (w := composition.outer.target.dimension)
      (vecOf := realization.vecOf)
      (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin)

/-- The Hadamard symbol of the selected inner polynomial at every decomposed inner point is the
value of the inner RM-Hadamard message there. -/
theorem innerSourceSelectedPolynomial_symbol
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : composition.inner.sourceDomain.Decoded)
    (p : Fin composition.outer.target.dimension → realization.F)
    (y : Fin composition.inner.source.extensionDegree → realization.L) : by
    letI := realization.fieldF
    letI := realization.fieldL
    exact
      (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin).1 (p, y) =
        RMHadEncoder.hadEncode (realization.vecOf
          (MvPolynomial.eval p (realization.innerSourceSelectedPolynomial fin))) y := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  let finCode :=
    FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin
  change finCode.1 (p, y) =
    RMHadEncoder.hadEncode
      (realization.vecOf
        (MvPolynomial.eval p
          (ConcreteInnerRMHad.extractRMHadPolynomialWithDegree realization.vecOf finCode))) y
  rw [ConcreteInnerRMHad.extractRMHadPolynomialWithDegree_eq realization.vecOf finCode]
  rfl

/-- The RM polynomial selected by a composed RM-Hadamard decoded message. -/
noncomputable def composedSourceSelectedPolynomial
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : realization.composedDomain.Decoded) :
    (let := realization.fieldF;
      MvPolynomial (Fin composition.outer.source.dimension) realization.F) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  exact
    ConcreteInnerRMHad.extractRMHadPolynomialWithDegree
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      (degree := input.input.source.rm.decodingDegree)
      (w := composition.outer.source.dimension)
      realization.vecOf
      (FunctionDomain.decodedEquivOfEq realization.composedDomain_eq_code fin)

/-- The selected composed RM-Hadamard polynomial has the original source decoding-degree
bound. -/
theorem composedSourceSelectedPolynomial_degree
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : realization.composedDomain.Decoded) : by
    letI := realization.fieldF
    exact
      (realization.composedSourceSelectedPolynomial fin).totalDegree ≤
        input.input.source.rm.decodingDegree := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  unfold composedSourceSelectedPolynomial
  exact
    ConcreteInnerRMHad.extractRMHadPolynomialWithDegree_deg
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      (degree := input.input.source.rm.decodingDegree)
      (w := composition.outer.source.dimension)
      (vecOf := realization.vecOf)
      (FunctionDomain.decodedEquivOfEq realization.composedDomain_eq_code fin)

/-- The Hadamard symbol of the selected composed polynomial at every decomposed source point is
the value of the composed RM-Hadamard message there. -/
theorem composedSourceSelectedPolynomial_symbol
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : realization.composedDomain.Decoded)
    (x : Fin composition.outer.source.dimension → realization.F)
    (y : Fin composition.inner.source.extensionDegree → realization.L) : by
    letI := realization.fieldF
    letI := realization.fieldL
    exact
      (FunctionDomain.decodedEquivOfEq realization.composedDomain_eq_code fin).1 (x, y) =
        RMHadEncoder.hadEncode (realization.vecOf
          (MvPolynomial.eval x (realization.composedSourceSelectedPolynomial fin))) y := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  let finCode :=
    FunctionDomain.decodedEquivOfEq realization.composedDomain_eq_code fin
  change finCode.1 (x, y) =
    RMHadEncoder.hadEncode
      (realization.vecOf
        (MvPolynomial.eval x
          (ConcreteInnerRMHad.extractRMHadPolynomialWithDegree realization.vecOf finCode))) y
  rw [ConcreteInnerRMHad.extractRMHadPolynomialWithDegree_eq realization.vecOf finCode]
  rfl

/-- Source-side §15 transport alignment: `messageTransport` turns an outer-source decoded RM
message into the composed RM-Hadamard symbols of its selected polynomial. -/
theorem concreteMessageTransport_selectedPolynomial_symbol
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fout : composition.outer.sourceDomain.Decoded)
    (x : Fin composition.outer.source.dimension → realization.F)
    (y : Fin composition.inner.source.extensionDegree → realization.L) : by
    letI := realization.fieldF
    letI := realization.fieldL
    exact
      (FunctionDomain.decodedEquivOfEq realization.composedDomain_eq_code
          (realization.concreteMessageTransport fout)).1 (x, y) =
        RMHadEncoder.hadEncode (realization.vecOf
          (MvPolynomial.eval x (realization.outerSourceSelectedPolynomial fout))) y := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  rw [realization.concreteMessageTransport_eq_code fout]
  change
    (ConcreteInnerRMHad.messageTransportDecodedWithDegree
        input.input.source.rm.decodingDegree composition.outer.source.dimension
        realization.vecOf
        (FunctionDomain.decodedEquivOfEq realization.outerSourceDomain_eq_rmCode fout)).1
      (x, y) =
      RMHadEncoder.hadEncode
        (realization.vecOf
          (MvPolynomial.eval x
            (ConcreteInnerRMHad.extractRMPolynomialWithDegree
              (FunctionDomain.decodedEquivOfEq realization.outerSourceDomain_eq_rmCode fout)))) y
  rfl

/-- Target-side §15 transport alignment: applying `innerMsgToOuterTarget` to an inner
RM-Hadamard decoded message gives the outer-target RM values of its selected polynomial. -/
theorem concreteInnerMsgToOuterTarget_selectedPolynomial_eval
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : composition.inner.sourceDomain.Decoded)
    (p : Fin composition.outer.target.dimension → realization.F) : by
    letI := realization.fieldF
    exact
      (FunctionDomain.decodedEquivOfEq realization.outerTargetDomain_eq_rmCode
          (realization.concreteInnerMsgToOuterTarget fin)).1 p =
        MvPolynomial.eval p (realization.innerSourceSelectedPolynomial fin) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  rw [realization.concreteInnerMsgToOuterTarget_eq_code fin]
  rfl

/-- The polynomial selected from `innerMsgToOuterTarget fin` agrees pointwise with the
polynomial selected from `fin`. This turns the outer target oracle read into the polynomial
equality hypothesis of the §18 edge algebra. -/
theorem outerTargetSelectedPolynomial_innerMsgToOuterTarget_eval
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : composition.inner.sourceDomain.Decoded)
    (p : Fin composition.outer.target.dimension → realization.F) : by
    letI := realization.fieldF
    exact
      MvPolynomial.eval p
          (realization.outerTargetSelectedPolynomial
            (realization.concreteInnerMsgToOuterTarget fin)) =
        MvPolynomial.eval p (realization.innerSourceSelectedPolynomial fin) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  rw [realization.outerTargetSelectedPolynomial_eval]
  exact realization.concreteInnerMsgToOuterTarget_selectedPolynomial_eval fin p

/-- Form of `outerSourceSelectedPolynomial_eval` on the original domain: after undoing the
`outerSourceDomain_eq_rmCode` value transport, the selected RM polynomial recovers the
original decoded outer-source message at the original source-domain point. -/
theorem outerSourceSelectedPolynomial_eval_at_domainPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fout : composition.outer.sourceDomain.Decoded)
    (x : composition.outer.sourceDomain.Point) : by
    letI := realization.fieldF
    exact
      (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm
          (MvPolynomial.eval
            (FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode x)
            (realization.outerSourceSelectedPolynomial fout)) =
        fout.1 x := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let xCode :=
    FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode x
  calc
    (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm
        (MvPolynomial.eval xCode (realization.outerSourceSelectedPolynomial fout))
        =
      (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm
        ((FunctionDomain.decodedEquivOfEq realization.outerSourceDomain_eq_rmCode fout).1
          xCode) := by
        exact congrArg _ (realization.outerSourceSelectedPolynomial_eval fout xCode)
    _ = fout.1 x := by
        rw [FunctionDomain.decodedEquivOfEq_apply]
        simp [xCode]

/-- Form of `outerTargetSelectedPolynomial_eval` on the original domain: after undoing the
`outerTargetDomain_eq_rmCode` value transport, the selected RM polynomial recovers the
original decoded outer-target message at the original target-domain point. -/
theorem outerTargetSelectedPolynomial_eval_at_domainPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (target : composition.outer.targetDomain.Decoded)
    (p : composition.outer.targetDomain.Point) : by
    letI := realization.fieldF
    exact
      (FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
          (MvPolynomial.eval
            (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode p)
            (realization.outerTargetSelectedPolynomial target)) =
        target.1 p := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let pCode :=
    FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode p
  calc
    (FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
        (MvPolynomial.eval pCode (realization.outerTargetSelectedPolynomial target))
        =
      (FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
        ((FunctionDomain.decodedEquivOfEq realization.outerTargetDomain_eq_rmCode target).1
          pCode) := by
        exact congrArg _ (realization.outerTargetSelectedPolynomial_eval target pCode)
    _ = target.1 p := by
        rw [FunctionDomain.decodedEquivOfEq_apply]
        simp [pCode]

/-- **Encoded form on the original domain** of `outerTargetSelectedPolynomialEnc_eval`: after
undoing the value transport, the encoded-selected RM polynomial recovers the original encoded
outer-target message at the original target point. Proved from the pointwise agreement
`outerTargetSelectedPolynomialEnc_eval_eq_decoded` and the decoded
`outerTargetSelectedPolynomial_eval_at_domainPoint`, since `encodedToDecoded` preserves the
underlying function. -/
theorem outerTargetSelectedPolynomialEnc_eval_at_domainPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (target : composition.outer.targetDomain.Encoded)
    (p : composition.outer.targetDomain.Point) : by
    letI := realization.fieldF
    exact
      (FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
          (MvPolynomial.eval
            (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode p)
            (realization.outerTargetSelectedPolynomialEnc target)) =
        target.1 p := by
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let pCode :=
    FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode p
  let targetDec := FunctionDomain.encodedToDecoded composition.outer.targetDomain target
  have hbridge :
      MvPolynomial.eval pCode (realization.outerTargetSelectedPolynomialEnc target) =
        MvPolynomial.eval pCode (realization.outerTargetSelectedPolynomial targetDec) :=
    realization.outerTargetSelectedPolynomialEnc_eval_eq_decoded target pCode
  rw [hbridge]
  have hdec :
      (FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
          (MvPolynomial.eval pCode (realization.outerTargetSelectedPolynomial targetDec)) =
        targetDec.1 p :=
    realization.outerTargetSelectedPolynomial_eval_at_domainPoint targetDec p
  exact hdec

/-- Form of `innerSourceSelectedPolynomial_symbol` on the original domain: after undoing the
`inner_sourceDomain_eq_code` value transport, the selected polynomial's Hadamard symbol is
the original decoded inner-source message at the original inner source point. -/
theorem innerSourceSelectedPolynomial_symbol_at_domainPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : composition.inner.sourceDomain.Decoded)
    (xy : composition.inner.sourceDomain.Point) : by
    letI := realization.fieldF
    letI := realization.fieldL
    exact
      (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.inner_sourceDomain_eq_code xy).1
                (realization.innerSourceSelectedPolynomial fin)))
            (FunctionDomain.pointEquivOfEq realization.inner_sourceDomain_eq_code xy).2) =
        fin.1 xy := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  let xyCode :=
    FunctionDomain.pointEquivOfEq realization.inner_sourceDomain_eq_code xy
  calc
    (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
        (RMHadEncoder.hadEncode (K := realization.L)
          (realization.vecOf
            (MvPolynomial.eval xyCode.1 (realization.innerSourceSelectedPolynomial fin)))
          xyCode.2)
        =
      (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
        ((FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin).1
          xyCode) := by
        cases xyCode with
        | mk p y =>
            exact
              congrArg
                (fun z =>
                  (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm z)
                (realization.innerSourceSelectedPolynomial_symbol fin p y).symm
    _ = fin.1 xy := by
        rw [FunctionDomain.decodedEquivOfEq_apply]
        simp [xyCode]

/-- Form of `composedSourceSelectedPolynomial_symbol` on the original domain: after undoing the
`composedDomain_eq_code` value transport, the selected polynomial's Hadamard symbol is the
original decoded composed message at the original composed-domain point. -/
theorem composedSourceSelectedPolynomial_symbol_at_domainPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : realization.composedDomain.Decoded)
    (xy : realization.composedDomain.Point) : by
    letI := realization.fieldF
    letI := realization.fieldL
    exact
      (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.composedDomain_eq_code xy).1
                (realization.composedSourceSelectedPolynomial fin)))
            (FunctionDomain.pointEquivOfEq realization.composedDomain_eq_code xy).2) =
        fin.1 xy := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  let xyCode :=
    FunctionDomain.pointEquivOfEq realization.composedDomain_eq_code xy
  calc
    (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
        (RMHadEncoder.hadEncode (K := realization.L)
          (realization.vecOf
            (MvPolynomial.eval xyCode.1 (realization.composedSourceSelectedPolynomial fin)))
          xyCode.2)
        =
      (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
        ((FunctionDomain.decodedEquivOfEq realization.composedDomain_eq_code fin).1
          xyCode) := by
        cases xyCode with
        | mk x y =>
            exact
              congrArg
                (fun z =>
                  (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm z)
                (realization.composedSourceSelectedPolynomial_symbol fin x y).symm
    _ = fin.1 xy := by
        rw [FunctionDomain.decodedEquivOfEq_apply]
        simp [xyCode]

/-- The outer RM encoded message extracted from an encoded composed RM-Hadamard codeword.
For an encoded composed message `f : D◇_enc`, the composed RM ⋄ Had domain is the two-degree
`codeInnerDomWithDegree2 d d'`, whose encoded set is `{deg ≤ d}` (`d =
input.source.rm.encodingDegree`). The polynomial of degree `≤ d` is extracted from the encoded
membership proof (`extractEncodedRMHadPolynomial2`), not from the decoded projection (which only
gives degree `≤ d'`), and re-encoded as an outer-source RM codeword of degree `≤ d` in the
encoded set of `reedMullerFunctionDomain F w d d'`. This is the outer message given to the §9.3
RM-RR completeness theorem. -/
noncomputable def concreteOuterSourceEncodedOfComposed
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded) :
    composition.outer.sourceDomain.Encoded := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  -- Transport the composed encoded codeword to the faithful two-degree code domain, then
  -- extract its polynomial witness of degree `≤ d` from the encoded membership.
  let fcode :
      (ConcreteInnerRMHad.codeInnerDomWithDegree2
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
        composition.outer.source.dimension
        input.input.source.rm.encodingDegree_le_decodingDegree
        realization.vecOf).Encoded :=
    FunctionDomain.encodedEquivOfEq realization.composedDomain_eq_code f
  let P := ConcreteInnerRMHad.extractEncodedRMHadPolynomial2 realization.vecOf fcode
  have hPdeg : P.totalDegree ≤ input.input.source.rm.encodingDegree :=
    ConcreteInnerRMHad.extractEncodedRMHadPolynomial2_deg realization.vecOf fcode
  -- Re-encode `P` as an outer-source RM codeword of degree `≤ d`.
  let codeEnc :
      (reedMullerFunctionDomain realization.F composition.outer.source.dimension
        input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
        input.input.source.rm.encodingDegree_le_decodingDegree).Encoded :=
    ⟨fun x : Fin composition.outer.source.dimension → realization.F => MvPolynomial.eval x P,
      ⟨P, hPdeg, rfl⟩⟩
  exact (FunctionDomain.encodedEquivOfEq realization.outerSourceDomain_eq_rmCode).symm codeEnc

/-- Transporting the extracted outer RM message back through §15 recovers the original
encoded composed RM-Hadamard message after decoding.

With this, in the §18 reading-consistency argument the auxiliary outer message `f_out` of the
§9.3 completeness theorem can be replaced by the composed codeword `f`. -/
theorem concreteMessageTransport_outerSourceEncodedOfComposed
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded) :
    realization.concreteMessageTransport
        (FunctionDomain.encodedToDecoded composition.outer.sourceDomain
          (realization.concreteOuterSourceEncodedOfComposed f)) =
      FunctionDomain.encodedToDecoded realization.composedDomain f := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  -- The encoded polynomial witness extracted from the composed codeword `f` (degree `≤ d`).
  let fcode :
      (ConcreteInnerRMHad.codeInnerDomWithDegree2
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
        composition.outer.source.dimension
        input.input.source.rm.encodingDegree_le_decodingDegree
        realization.vecOf).Encoded :=
    FunctionDomain.encodedEquivOfEq realization.composedDomain_eq_code f
  let Penc := ConcreteInnerRMHad.extractEncodedRMHadPolynomial2 realization.vecOf fcode
  -- `f`'s underlying composed message is the RM ⋄ Had codeword of `Penc`.
  have hf_eq :
      (FunctionDomain.decodedEquivOfEq realization.composedDomain_eq_code
          (FunctionDomain.encodedToDecoded realization.composedDomain f)).1 =
        fun xy => RMHadEncoder.hadEncode (K := realization.L)
          (realization.vecOf (RMHadEncoder.rmEncode (K := realization.F)
            (n := composition.outer.source.dimension) Penc xy.1)) xy.2 := by
    rw [← FunctionDomain.encodedEquivOfEq_decoded realization.composedDomain_eq_code f]
    exact ConcreteInnerRMHad.extractEncodedRMHadPolynomial2_eq realization.vecOf fcode
  -- Both sides agree after transporting to the faithful composed code domain.
  apply (FunctionDomain.decodedEquivOfEq realization.composedDomain_eq_code).injective
  rw [realization.concreteMessageTransport_eq_code]
  apply Subtype.ext
  funext xy
  obtain ⟨x, y⟩ := xy
  -- Right side: the composed codeword of `Penc` read at `(x, y)`.
  rw [hf_eq]
  -- Left side: `messageTransport` of the outer-source decoded message (eval table of `Penc`),
  -- through the two-degree decoded equivalence (identity on the underlying function).
  rw [ConcreteInnerRMHad.codeInnerDomWithDegree2_decodedEquiv_apply]
  show ReadingSoundnessConcrete.messageTransport realization.vecOf
        (ConcreteInnerRMHad.extractRMPolynomialWithDegree
          (realization.outerSourceCodeDecoded
            (FunctionDomain.encodedToDecoded composition.outer.sourceDomain
              (realization.concreteOuterSourceEncodedOfComposed f)))) (x, y)
      = _
  rw [ReadingSoundnessConcrete.messageTransport]
  -- Both reduce to `hadEncode (vecOf (eval x ·)) y`; the two polynomials share an eval table.
  congr 2
  -- `eval x (extractRMPolynomialWithDegree (outerSourceCodeDecoded …)) = eval x Penc`.
  have hval :=
    realization.outerSourceCodeDecoded_apply
      (FunctionDomain.encodedToDecoded composition.outer.sourceDomain
        (realization.concreteOuterSourceEncodedOfComposed f)) x
  rw [show RMHadEncoder.rmEncode (K := realization.F)
        (n := composition.outer.source.dimension)
        (ConcreteInnerRMHad.extractRMPolynomialWithDegree
          (realization.outerSourceCodeDecoded
            (FunctionDomain.encodedToDecoded composition.outer.sourceDomain
              (realization.concreteOuterSourceEncodedOfComposed f)))) x
      = (realization.outerSourceCodeDecoded
          (FunctionDomain.encodedToDecoded composition.outer.sourceDomain
            (realization.concreteOuterSourceEncodedOfComposed f))).1 x from
      congrFun
        (ConcreteInnerRMHad.extractRMPolynomialWithDegree_eq
          (realization.outerSourceCodeDecoded
            (FunctionDomain.encodedToDecoded composition.outer.sourceDomain
              (realization.concreteOuterSourceEncodedOfComposed f)))).symm x]
  rw [hval]
  -- `(decodedEquivOfEq field (encodedToDecoded outer (concreteOuterSourceEncodedOfComposed f))).1 x
  --   = eval x Penc`: the encoded codeword cancels the `encodedEquivOfEq.symm`.
  show (FunctionDomain.decodedEquivOfEq realization.outerSourceDomain_eq_rmCode
      (FunctionDomain.encodedToDecoded composition.outer.sourceDomain
        (realization.concreteOuterSourceEncodedOfComposed f))).1 x
      = RMHadEncoder.rmEncode (K := realization.F)
          (n := composition.outer.source.dimension) Penc x
  unfold concreteOuterSourceEncodedOfComposed
  rw [← FunctionDomain.encodedEquivOfEq_decoded realization.outerSourceDomain_eq_rmCode,
    Equiv.apply_symm_apply]
  rfl

/-- The outer A-side encoded assignment supplied by the §9.3 RM-RR completeness theorem
for the RM message extracted from the composed RM-Hadamard codeword. -/
noncomputable def concreteOuterEncodedCAOfComposed
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point) :
    (composition.outer.instanceOf tuple).evalGraph.graph.A →
      (composition.outer.instanceOf tuple).SigmaA.Encoded :=
  Classical.choose
    ((composition.outer.instanceOf tuple).encoding
      (realization.concreteOuterSourceEncodedOfComposed f))

/-- The outer B-side encoded assignment supplied by the §9.3 RM-RR completeness theorem
for the RM message extracted from the composed RM-Hadamard codeword. -/
noncomputable def concreteOuterEncodedCBOfComposed
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point) :
    (composition.outer.instanceOf tuple).evalGraph.graph.B →
      composition.outer.targetDomain.Encoded :=
  Classical.choose
    (Classical.choose_spec
      ((composition.outer.instanceOf tuple).encoding
        (realization.concreteOuterSourceEncodedOfComposed f)))

/-- Decoded form of `concreteOuterEncodedCAOfComposed`. -/
noncomputable def concreteOuterCAOfComposed
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point) :
    (composition.outer.instanceOf tuple).evalGraph.graph.A →
      (composition.outer.instanceOf tuple).SigmaA.Decoded :=
  fun a =>
    FunctionDomain.encodedToDecoded (composition.outer.instanceOf tuple).SigmaA
      (realization.concreteOuterEncodedCAOfComposed f tuple a)

/-- Decoded form of `concreteOuterEncodedCBOfComposed`. -/
noncomputable def concreteOuterCBOfComposed
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point) :
    (composition.outer.instanceOf tuple).evalGraph.graph.B →
      composition.outer.targetDomain.Decoded :=
  fun b =>
    FunctionDomain.encodedToDecoded composition.outer.targetDomain
      (realization.concreteOuterEncodedCBOfComposed f tuple b)

/-- The §9.3 outer completeness theorem gives both outer edge satisfaction and outer
read-forcing for the RM message extracted from the composed RM-Hadamard codeword. -/
theorem concreteOuterEncoding_satisfies_reads_of_composed
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (e : (composition.outer.instanceOf tuple).evalGraph.graph.Edge) :
    (composition.outer.instanceOf tuple).evalGraph.graph.SatisfiesEdgeUnder
        (realization.concreteOuterCAOfComposed f tuple)
        (realization.concreteOuterCBOfComposed f tuple) e ∧
      (composition.outer.instanceOf tuple).evalGraph.EdgeReadsUnder
        (realization.concreteOuterCAOfComposed f tuple)
        (realization.concreteOuterCBOfComposed f tuple) e
        (FunctionDomain.encodedToDecoded composition.outer.sourceDomain
          (realization.concreteOuterSourceEncodedOfComposed f)) := by
  change
    (composition.outer.instanceOf tuple).evalGraph.graph.SatisfiesEdgeUnder
        (fun a =>
          FunctionDomain.encodedToDecoded (composition.outer.instanceOf tuple).SigmaA
            (realization.concreteOuterEncodedCAOfComposed f tuple a))
        (fun b =>
          FunctionDomain.encodedToDecoded composition.outer.targetDomain
            (realization.concreteOuterEncodedCBOfComposed f tuple b)) e ∧
      (composition.outer.instanceOf tuple).evalGraph.EdgeReadsUnder
        (fun a =>
          FunctionDomain.encodedToDecoded (composition.outer.instanceOf tuple).SigmaA
            (realization.concreteOuterEncodedCAOfComposed f tuple a))
        (fun b =>
          FunctionDomain.encodedToDecoded composition.outer.targetDomain
            (realization.concreteOuterEncodedCBOfComposed f tuple b)) e
        (FunctionDomain.encodedToDecoded composition.outer.sourceDomain
          (realization.concreteOuterSourceEncodedOfComposed f))
  unfold concreteOuterEncodedCAOfComposed concreteOuterEncodedCBOfComposed
  exact
    Classical.choose_spec
      (Classical.choose_spec
        ((composition.outer.instanceOf tuple).encoding
          (realization.concreteOuterSourceEncodedOfComposed f))) e

/-- The encoded outer assignment satisfies every left vertex of the outer tree reader.

This extracts the `sat a σ` part from edge completeness by choosing one outgoing edge from
`a`, using the positive outer left degree. -/
theorem concreteOuterEncoding_sat_left_of_composed
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a : (composition.outer.instanceOf tuple).evalGraph.graph.A) :
    (composition.outer.instanceOf tuple).evalGraph.graph.sat a
      (realization.concreteOuterCAOfComposed f tuple a) := by
  classical
  let G := (composition.outer.instanceOf tuple).evalGraph.graph
  have hcard :
      Fintype.card {e : G.Edge // G.left e = a} = composition.outer.params.degLeft := by
    exact composition.outer.output_leftDegree_eq tuple a
  have hpos : 0 < Fintype.card {e : G.Edge // G.left e = a} := by
    rw [hcard]
    exact composition.outer.params.degLeft_pos
  obtain ⟨edge⟩ : Nonempty {e : G.Edge // G.left e = a} :=
    Fintype.card_pos_iff.mp hpos
  have hsat :=
    (realization.concreteOuterEncoding_satisfies_reads_of_composed f tuple edge.1).1
  exact edge.2 ▸ hsat.1

/-- Outer-edge satisfaction identifies the two selected target-side RM polynomials attached
to the projected left message and the right endpoint message. -/
theorem outerSatisfiedEdge_selectedPolynomial_eval_eq
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (CA : (composition.outer.instanceOf tuple).evalGraph.graph.A →
      (composition.outer.instanceOf tuple).SigmaA.Decoded)
    (CB : (composition.outer.instanceOf tuple).evalGraph.graph.B →
      composition.outer.targetDomain.Decoded)
    (e : (composition.outer.instanceOf tuple).evalGraph.graph.Edge)
    (hSat :
      (composition.outer.instanceOf tuple).evalGraph.graph.SatisfiesEdgeUnder CA CB e)
    (p : Fin composition.outer.target.dimension → realization.F) : by
    letI := realization.fieldF
    exact
      MvPolynomial.eval p
          (realization.outerTargetSelectedPolynomial
            ((composition.outer.instanceOf tuple).evalGraph.graph.proj
              ((composition.outer.instanceOf tuple).evalGraph.graph.left e)
              (CA ((composition.outer.instanceOf tuple).evalGraph.graph.left e))
              ((composition.outer.instanceOf tuple).evalGraph.graph.label e))) =
        MvPolynomial.eval p
          (realization.outerTargetSelectedPolynomial
            (CB ((composition.outer.instanceOf tuple).evalGraph.graph.right e))) := by
  let _ := realization.fieldF
  rcases hSat with ⟨_hsat, hproj⟩
  rw [hproj]

/-- The outer right-reader's Def. 7.5 tuple-evaluation law, combined with
`EdgeReadsUnder`, gives the selected-polynomial value of the right endpoint at the
outer target evaluation point read by `b`. -/
theorem outerRightRead_selectedPolynomial_eval_at_targetEvalPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (CA : (composition.outer.instanceOf tuple).evalGraph.graph.A →
      (composition.outer.instanceOf tuple).SigmaA.Decoded)
    (CB : (composition.outer.instanceOf tuple).evalGraph.graph.B →
      composition.outer.targetDomain.Decoded)
    (e : (composition.outer.instanceOf tuple).evalGraph.graph.Edge)
    (fout : composition.outer.sourceDomain.Decoded)
    (hRead :
      (composition.outer.instanceOf tuple).evalGraph.EdgeReadsUnder CA CB e fout)
    (j : Fin composition.outer.tupleArity) : by
    letI := realization.fieldF
    exact
      composition.outerTree.valueEquiv
          ((FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
            (MvPolynomial.eval
              (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                (composition.outerTree.targetEvalPoints tuple
                  ((composition.outer.instanceOf tuple).evalGraph.graph.right e) j))
              (realization.outerTargetSelectedPolynomial
                (CB ((composition.outer.instanceOf tuple).evalGraph.graph.right e))))) =
        fout.1 (tuple
          ((composition.outer.instanceOf tuple).evalGraph.tupleIndex
            ((composition.outer.instanceOf tuple).evalGraph.graph.right e)) j) := by
  let _ := realization.fieldF
  let G := (composition.outer.instanceOf tuple).evalGraph
  have hReadEval :
      G.eval (G.graph.right e) (CB (G.graph.right e)) j =
        fout.1 (tuple (G.tupleIndex (G.graph.right e)) j) := by
    exact hRead j
  have hEval :
      G.eval (G.graph.right e) (CB (G.graph.right e)) j =
        composition.outerTree.valueEquiv
          ((CB (G.graph.right e)).1
            (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j)) :=
    composition.outerTree.eval_targetEvalPoints tuple (G.graph.right e)
      (CB (G.graph.right e)) j
  have hTargetValue :
      (FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
          (MvPolynomial.eval
            (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
              (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j))
            (realization.outerTargetSelectedPolynomial (CB (G.graph.right e)))) =
        (CB (G.graph.right e)).1
          (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j) :=
    realization.outerTargetSelectedPolynomial_eval_at_domainPoint
      (CB (G.graph.right e))
      (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j)
  rw [hTargetValue]
  exact hEval.symm.trans hReadEval

/-- Pointwise read-forcing for the selected left-projection polynomial at an outer
satisfied edge: satisfaction replaces the projected left target message by `CB(right e)`,
and the right-reader's tuple-evaluation law/`EdgeReadsUnder` then identifies its selected
RM value at `targetEvalPoints` with the read outer-source message value. -/
theorem outerSatisfiedRead_selectedProjection_eval_at_targetEvalPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (CA : (composition.outer.instanceOf tuple).evalGraph.graph.A →
      (composition.outer.instanceOf tuple).SigmaA.Decoded)
    (CB : (composition.outer.instanceOf tuple).evalGraph.graph.B →
      composition.outer.targetDomain.Decoded)
    (e : (composition.outer.instanceOf tuple).evalGraph.graph.Edge)
    (fout : composition.outer.sourceDomain.Decoded)
    (hSat :
      (composition.outer.instanceOf tuple).evalGraph.graph.SatisfiesEdgeUnder CA CB e)
    (hRead :
      (composition.outer.instanceOf tuple).evalGraph.EdgeReadsUnder CA CB e fout)
    (j : Fin composition.outer.tupleArity) : by
    letI := realization.fieldF
    exact
      composition.outerTree.valueEquiv
          ((FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
            (MvPolynomial.eval
              (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                (composition.outerTree.targetEvalPoints tuple
                  ((composition.outer.instanceOf tuple).evalGraph.graph.right e) j))
              (realization.outerTargetSelectedPolynomial
                ((composition.outer.instanceOf tuple).evalGraph.graph.proj
                  ((composition.outer.instanceOf tuple).evalGraph.graph.left e)
                  (CA ((composition.outer.instanceOf tuple).evalGraph.graph.left e))
                  ((composition.outer.instanceOf tuple).evalGraph.graph.label e))))) =
        fout.1 (tuple
          ((composition.outer.instanceOf tuple).evalGraph.tupleIndex
            ((composition.outer.instanceOf tuple).evalGraph.graph.right e)) j) := by
  let _ := realization.fieldF
  let G := (composition.outer.instanceOf tuple).evalGraph
  have hPoly :
      MvPolynomial.eval
          (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
            (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j))
          (realization.outerTargetSelectedPolynomial
            (G.graph.proj (G.graph.left e) (CA (G.graph.left e)) (G.graph.label e))) =
        MvPolynomial.eval
          (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
            (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j))
          (realization.outerTargetSelectedPolynomial (CB (G.graph.right e))) :=
    realization.outerSatisfiedEdge_selectedPolynomial_eval_eq tuple CA CB e hSat
      (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
        (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j))
  rw [hPoly]
  exact
    realization.outerRightRead_selectedPolynomial_eval_at_targetEvalPoint
      tuple CA CB e fout hRead j

/-- Scalar form of outer read-forcing. At a satisfied and read outer edge, the RM value selected
by the projected left target message at the right-reader query point equals, in `F`, the RM value
selected by the read outer-source message at the corresponding composed tuple point. -/
theorem outerSatisfiedRead_selectedProjection_eval_eq_outerSource
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (CA : (composition.outer.instanceOf tuple).evalGraph.graph.A →
      (composition.outer.instanceOf tuple).SigmaA.Decoded)
    (CB : (composition.outer.instanceOf tuple).evalGraph.graph.B →
      composition.outer.targetDomain.Decoded)
    (e : (composition.outer.instanceOf tuple).evalGraph.graph.Edge)
    (fout : composition.outer.sourceDomain.Decoded)
    (hSat :
      (composition.outer.instanceOf tuple).evalGraph.graph.SatisfiesEdgeUnder CA CB e)
    (hRead :
      (composition.outer.instanceOf tuple).evalGraph.EdgeReadsUnder CA CB e fout)
    (j : Fin composition.outer.tupleArity) : by
    letI := realization.fieldF
    exact
      MvPolynomial.eval
          (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
            (composition.outerTree.targetEvalPoints tuple
              ((composition.outer.instanceOf tuple).evalGraph.graph.right e) j))
          (realization.outerTargetSelectedPolynomial
            ((composition.outer.instanceOf tuple).evalGraph.graph.proj
              ((composition.outer.instanceOf tuple).evalGraph.graph.left e)
              (CA ((composition.outer.instanceOf tuple).evalGraph.graph.left e))
              ((composition.outer.instanceOf tuple).evalGraph.graph.label e))) =
        MvPolynomial.eval
          (FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode
            (tuple
              ((composition.outer.instanceOf tuple).evalGraph.tupleIndex
                ((composition.outer.instanceOf tuple).evalGraph.graph.right e)) j))
          (realization.outerSourceSelectedPolynomial fout) := by
  let _ := realization.fieldF
  let G := (composition.outer.instanceOf tuple).evalGraph
  let pTarget :=
    FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
      (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j)
  let xSource := tuple (G.tupleIndex (G.graph.right e)) j
  let xCode := FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode xSource
  let targetValue :=
    MvPolynomial.eval pTarget
      (realization.outerTargetSelectedPolynomial
        (G.graph.proj (G.graph.left e) (CA (G.graph.left e)) (G.graph.label e)))
  let sourceValue :=
    MvPolynomial.eval xCode (realization.outerSourceSelectedPolynomial fout)
  have hReadValue :
      composition.outerTree.valueEquiv
          ((FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
            targetValue) =
        fout.1 xSource := by
    change
      composition.outerTree.valueEquiv
          ((FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
            (MvPolynomial.eval
              (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j))
              (realization.outerTargetSelectedPolynomial
                (G.graph.proj (G.graph.left e) (CA (G.graph.left e)) (G.graph.label e))))) =
        fout.1 (tuple (G.tupleIndex (G.graph.right e)) j)
    exact
      realization.outerSatisfiedRead_selectedProjection_eval_at_targetEvalPoint
        tuple CA CB e fout hSat hRead j
  have hReadValueF :
      (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm
          targetValue =
        fout.1 xSource := by
    rw [← hReadValue]
    exact (realization.outerValueEquiv_code targetValue).symm
  have hSourceValue :
      (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm
          sourceValue =
        fout.1 xSource := by
    change
      (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm
          (MvPolynomial.eval
            (FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode xSource)
            (realization.outerSourceSelectedPolynomial fout)) =
        fout.1 xSource
    exact realization.outerSourceSelectedPolynomial_eval_at_domainPoint fout xSource
  have hTransported :
      (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm
          targetValue =
        (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm
          sourceValue := by
    exact hReadValueF.trans hSourceValue.symm
  exact
    (FunctionDomain.valueEquivOfEq realization.outerSourceDomain_eq_rmCode).symm.injective
      hTransported

/-- Source-side §15 transport at a composed point. Evaluating `messageTransport fout` at a point
of the composed domain gives the Hadamard symbol of the selected outer-source RM polynomial at the
`F^m` coordinate supplied by `composedPointEquiv`. -/
theorem concreteMessageTransport_selectedPolynomial_at_composedPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fout : composition.outer.sourceDomain.Decoded)
    (xy : realization.composedDomain.Point) : by
    letI := realization.fieldF
    letI := realization.fieldL
    exact
      (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode
                  (realization.composedPointEquiv xy).1)
                (realization.outerSourceSelectedPolynomial fout)))
            (realization.composedPointEquiv xy).2) =
        (realization.concreteMessageTransport fout).1 xy := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  let codePoint := FunctionDomain.pointEquivOfEq realization.composedDomain_eq_code xy
  have hPoint :
      (FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode
          (realization.composedPointEquiv xy).1,
        (realization.composedPointEquiv xy).2) = codePoint :=
    realization.composedPointEquiv_code xy
  calc
    (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
        (RMHadEncoder.hadEncode (K := realization.L)
          (realization.vecOf
            (MvPolynomial.eval
              (FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode
                (realization.composedPointEquiv xy).1)
              (realization.outerSourceSelectedPolynomial fout)))
          (realization.composedPointEquiv xy).2)
        =
      (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
        ((FunctionDomain.decodedEquivOfEq realization.composedDomain_eq_code
            (realization.concreteMessageTransport fout)).1 codePoint) := by
        rw [← hPoint]
        exact
          congrArg
            (fun z => (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm z)
            (realization.concreteMessageTransport_selectedPolynomial_symbol fout
              (FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode
                (realization.composedPointEquiv xy).1)
              (realization.composedPointEquiv xy).2).symm
    _ = (realization.concreteMessageTransport fout).1 xy := by
        rw [FunctionDomain.decodedEquivOfEq_apply]
        simp [codePoint]

/-- Composed-message form of outer read-forcing. For a composed tuple, outer satisfaction and
read consistency identify the Hadamard symbol of the projected target polynomial at the
right-reader query point with the value of `messageTransport fout` at the corresponding composed
source point. -/
theorem outerSatisfiedRead_selectedProjection_messageTransport_at_composedTuple
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tupleD : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      realization.composedDomain.Point)
    (CA : (composition.outer.instanceOf
        (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.A →
      (composition.outer.instanceOf
        (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).SigmaA.Decoded)
    (CB : (composition.outer.instanceOf
        (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.B →
      composition.outer.targetDomain.Decoded)
    (e : (composition.outer.instanceOf
        (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.Edge)
    (fout : composition.outer.sourceDomain.Decoded)
    (hSat :
      ComposableConstraintGraph.SatisfiesEdgeUnder
        ((composition.outer.instanceOf
          (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph)
        CA CB e)
    (hRead :
      RightComposableEvaluationGraph.EdgeReadsUnder
        ((composition.outer.instanceOf
          (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph)
        CA CB e fout)
    (j : Fin composition.outer.tupleArity) : by
    letI := realization.fieldF
    letI := realization.fieldL
    let tuple :=
      fun i j => (realization.composedPointEquiv (tupleD i j)).1
    let G := (composition.outer.instanceOf tuple).evalGraph
    let xy := tupleD (G.tupleIndex (G.graph.right e)) j
    exact
      (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                  (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j))
                (realization.outerTargetSelectedPolynomial
                  (G.graph.proj (G.graph.left e) (CA (G.graph.left e)) (G.graph.label e)))))
            (realization.composedPointEquiv xy).2) =
        (realization.concreteMessageTransport fout).1 xy := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  let tuple :=
    fun i j => (realization.composedPointEquiv (tupleD i j)).1
  let G := (composition.outer.instanceOf tuple).evalGraph
  let xy := tupleD (G.tupleIndex (G.graph.right e)) j
  have hEval :
      MvPolynomial.eval
          (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
            (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j))
          (realization.outerTargetSelectedPolynomial
            (G.graph.proj (G.graph.left e) (CA (G.graph.left e)) (G.graph.label e))) =
        MvPolynomial.eval
          (FunctionDomain.pointEquivOfEq realization.outerSourceDomain_eq_rmCode
            (tuple (G.tupleIndex (G.graph.right e)) j))
          (realization.outerSourceSelectedPolynomial fout) :=
    realization.outerSatisfiedRead_selectedProjection_eval_eq_outerSource
      tuple CA CB e fout hSat hRead j
  have hTransport :=
    realization.concreteMessageTransport_selectedPolynomial_at_composedPoint fout xy
  change
    (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
        (RMHadEncoder.hadEncode (K := realization.L)
          (realization.vecOf
            (MvPolynomial.eval
              (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j))
              (realization.outerTargetSelectedPolynomial
                (G.graph.proj (G.graph.left e) (CA (G.graph.left e)) (G.graph.label e)))))
          (realization.composedPointEquiv xy).2) =
      (realization.concreteMessageTransport fout).1 xy
  rw [hEval]
  exact hTransport

/-- The §18 inner-left codeword over the §9.4 source domain, obtained by transporting the
polynomial-level RM-Hadamard codeword from the code domain `innerCodeDomain`. -/
noncomputable def concreteInnerLeftCodeword
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (P : (let := realization.fieldF
      MvPolynomial (Fin composition.outer.target.dimension) realization.F))
    (hPdeg : (let := realization.fieldF
      P.totalDegree ≤ composition.inner.source.rm.encodingDegree)) :
    composition.inner.sourceDomain.Encoded := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  let codeEnc :
      (ConcreteInnerRMHad.codeInnerDomWithDegree2
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
        composition.outer.target.dimension
        composition.inner.source.rm.encodingDegree_le_decodingDegree
        realization.vecOf).Encoded :=
    ConcreteInnerRMHad.innerLeftCodewordWithDegree2
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
      composition.outer.target.dimension
      composition.inner.source.rm.encodingDegree_le_decodingDegree
      realization.vecOf P hPdeg
  exact (FunctionDomain.encodedEquivOfEq realization.inner_sourceDomain_eq_code).symm codeEnc

/-- The §18 inner-right codeword over the §9.4 source domain, obtained by transporting the
polynomial-level RM-Hadamard codeword from the code domain `innerCodeDomain`. -/
noncomputable def concreteInnerRightCodeword
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (Q : (let := realization.fieldF
      MvPolynomial (Fin composition.outer.target.dimension) realization.F))
    (hQdeg : (let := realization.fieldF
      Q.totalDegree ≤ composition.inner.source.rm.encodingDegree)) :
    composition.inner.sourceDomain.Encoded := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  let codeEnc :
      (ConcreteInnerRMHad.codeInnerDomWithDegree2
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
        composition.outer.target.dimension
        composition.inner.source.rm.encodingDegree_le_decodingDegree
        realization.vecOf).Encoded :=
    ConcreteInnerRMHad.innerRightCodewordWithDegree2
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
      composition.outer.target.dimension
      composition.inner.source.rm.encodingDegree_le_decodingDegree
      realization.vecOf Q hQdeg
  exact (FunctionDomain.encodedEquivOfEq realization.inner_sourceDomain_eq_code).symm codeEnc

/-- Transported to `innerCodeDomain`, `concreteInnerLeftCodeword` is the polynomial-level §18
codeword. -/
theorem concreteInnerLeftCodeword_eq_code
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (P : (let := realization.fieldF
      MvPolynomial (Fin composition.outer.target.dimension) realization.F))
    (hPdeg : (let := realization.fieldF
      P.totalDegree ≤ composition.inner.source.rm.encodingDegree)) : by
    letI := realization.fieldF
    letI := realization.fieldL
    letI := realization.fintypeF
    letI := realization.fintypeL
    letI := realization.decEqF
    letI := realization.decEqL
    exact
      FunctionDomain.encodedEquivOfEq realization.inner_sourceDomain_eq_code
          (realization.concreteInnerLeftCodeword P hPdeg) =
        ConcreteInnerRMHad.innerLeftCodewordWithDegree2
          (F := realization.F) (L := realization.L)
          (τ := composition.inner.source.extensionDegree)
          composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
          composition.outer.target.dimension
          composition.inner.source.rm.encodingDegree_le_decodingDegree
          realization.vecOf P hPdeg := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  unfold concreteInnerLeftCodeword
  simp
  exact Equiv.apply_symm_apply _ _

/-- Transported to `innerCodeDomain`, `concreteInnerRightCodeword` is the polynomial-level §18
codeword. -/
theorem concreteInnerRightCodeword_eq_code
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (Q : (let := realization.fieldF
      MvPolynomial (Fin composition.outer.target.dimension) realization.F))
    (hQdeg : (let := realization.fieldF
      Q.totalDegree ≤ composition.inner.source.rm.encodingDegree)) : by
    letI := realization.fieldF
    letI := realization.fieldL
    letI := realization.fintypeF
    letI := realization.fintypeL
    letI := realization.decEqF
    letI := realization.decEqL
    exact
      FunctionDomain.encodedEquivOfEq realization.inner_sourceDomain_eq_code
          (realization.concreteInnerRightCodeword Q hQdeg) =
        ConcreteInnerRMHad.innerRightCodewordWithDegree2
          (F := realization.F) (L := realization.L)
          (τ := composition.inner.source.extensionDegree)
          composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
          composition.outer.target.dimension
          composition.inner.source.rm.encodingDegree_le_decodingDegree
          realization.vecOf Q hQdeg := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  unfold concreteInnerRightCodeword
  simp
  exact Equiv.apply_symm_apply _ _


end Lemma95R2RMHadCodeDomainRealization

end

end
end PCP.MRTwoQuery
