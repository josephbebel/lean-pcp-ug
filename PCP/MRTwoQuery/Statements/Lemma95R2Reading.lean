import PCP.MRTwoQuery.Statements.Lemma95R2Realization

/-!
# Lemma 9.5, R2: evaluations of the selected polynomials and the §18 reading laws

For the concrete R2 RM-Hadamard code-domain realization of §9.5 of Moshkovitz–Raz, "Two Query
PCP with Sub-Constant Error": evaluations of the inner codewords built from the selected RM
polynomials, and the §18 laws `innerCodeword_consistency`, `reading_consistency` and
`satisfaction_consistency` for them, together with the nonemptiness and BAD₂ facts of the
RM-Hadamard code domains. This file is one of the modules re-exported by
`PCP.MRTwoQuery.Statements.Core`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

namespace Lemma95R2RMHadCodeDomainRealization
/-- Evaluation of the concrete R2 inner-left codeword on the realized domain. Evaluating the
realized inner codeword at a §9.4 source point, then carrying the value through
`composedValueEquiv`, gives the faithful Hadamard symbol of the selected target-side RM
polynomial at the `F^w × L^τ` decomposition supplied by `innerPointEquiv`. -/
theorem concreteInnerLeftCodeword_selectedPolynomial_at_innerPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (P : (letI := realization.fieldF
      MvPolynomial (Fin composition.outer.target.dimension) realization.F))
    (hPdeg : (letI := realization.fieldF
      P.totalDegree ≤ composition.inner.source.rm.encodingDegree))
    (xy : composition.inner.sourceDomain.Point) : by
    let _ := realization.fieldF
    let _ := realization.fieldL
    exact
      realization.composedValueEquiv
          ((FunctionDomain.encodedToDecoded composition.inner.sourceDomain
              (realization.concreteInnerLeftCodeword P hPdeg)).1 xy) =
        (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                  (realization.innerPointEquiv xy).1) P))
            (realization.innerPointEquiv xy).2) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  let actualEnc : composition.inner.sourceDomain.Encoded :=
    realization.concreteInnerLeftCodeword P hPdeg
  let actualDec : composition.inner.sourceDomain.Decoded :=
    FunctionDomain.encodedToDecoded composition.inner.sourceDomain actualEnc
  let codeDom : FunctionDomain := realization.innerCodeDomain
  let codeEnc : codeDom.Encoded :=
    ConcreteInnerRMHad.innerLeftCodewordWithDegree2
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
      composition.outer.target.dimension
      composition.inner.source.rm.encodingDegree_le_decodingDegree
      realization.vecOf P hPdeg
  let codeDec : codeDom.Decoded :=
    FunctionDomain.encodedToDecoded codeDom codeEnc
  let codePoint : codeDom.Point :=
    FunctionDomain.pointEquivOfEq realization.inner_sourceDomain_eq_code xy
  let targetPoint : Fin composition.outer.target.dimension → realization.F :=
    FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
      (realization.innerPointEquiv xy).1
  let query : Fin composition.inner.source.extensionDegree → realization.L :=
    (realization.innerPointEquiv xy).2
  let symbol : realization.L :=
    RMHadEncoder.hadEncode (K := realization.L)
      (realization.vecOf (MvPolynomial.eval targetPoint P)) query
  have hPoint : (targetPoint, query) = codePoint := by
    change
      (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
          (realization.innerPointEquiv xy).1,
        (realization.innerPointEquiv xy).2) =
        FunctionDomain.pointEquivOfEq realization.innerSourceDomain_eq_code xy
    exact realization.innerPointEquiv_code xy
  have hDecCode : FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code
        actualDec = codeDec := by
    calc
      FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code actualDec =
          FunctionDomain.encodedToDecoded codeDom
            (FunctionDomain.encodedEquivOfEq realization.inner_sourceDomain_eq_code actualEnc) := by
            exact
              (FunctionDomain.encodedEquivOfEq_decoded
                realization.inner_sourceDomain_eq_code actualEnc).symm
      _ = codeDec := by
            change
              FunctionDomain.encodedToDecoded codeDom
                  (FunctionDomain.encodedEquivOfEq realization.inner_sourceDomain_eq_code
                    (realization.concreteInnerLeftCodeword P hPdeg)) =
                FunctionDomain.encodedToDecoded codeDom codeEnc
            rw [realization.concreteInnerLeftCodeword_eq_code]
  have hDecodedAt :
      (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code actualDec).1
          codePoint =
        FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
          (actualDec.1 xy) := by
    rw [FunctionDomain.decodedEquivOfEq_apply]
    simp [codePoint]
  have hCodeAt : codeDec.1 codePoint = symbol := by
    rw [← hPoint]
    change
      (FunctionDomain.encodedToDecoded
          (ConcreteInnerRMHad.codeInnerDomWithDegree2
            (F := realization.F) (L := realization.L)
            (τ := composition.inner.source.extensionDegree)
            composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
            composition.outer.target.dimension
            composition.inner.source.rm.encodingDegree_le_decodingDegree
            realization.vecOf)
          (ConcreteInnerRMHad.innerLeftCodewordWithDegree2
            (F := realization.F) (L := realization.L)
            (τ := composition.inner.source.extensionDegree)
            composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
            composition.outer.target.dimension
            composition.inner.source.rm.encodingDegree_le_decodingDegree
            realization.vecOf P hPdeg)).1 (targetPoint, query) =
        symbol
    exact
      ConcreteInnerRMHad.innerLeftCodewordWithDegree2_apply
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
        composition.outer.target.dimension
        composition.inner.source.rm.encodingDegree_le_decodingDegree
        realization.vecOf P hPdeg (targetPoint, query)
  have hInnerValueCode :
      FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
          (actualDec.1 xy) = symbol := by
    have h1 : (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code
        actualDec).1 codePoint = codeDec.1 codePoint := by rw [hDecCode]
    exact (hDecodedAt.symm.trans h1).trans hCodeAt
  have hActualValue :
      actualDec.1 xy =
        (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm symbol := by
    calc
      actualDec.1 xy =
          (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
            (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
              (actualDec.1 xy)) := by simp
      _ = (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm symbol := by
            rw [hInnerValueCode]
  change realization.composedValueEquiv (actualDec.1 xy) =
    (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm symbol
  rw [hActualValue]
  change
    realization.composedValueEquiv
        ((FunctionDomain.valueEquivOfEq realization.innerSourceDomain_eq_code).symm symbol) =
      (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm symbol
  exact realization.composedValueEquiv_code symbol

/-- Evaluation of the concrete R2 inner-left codeword on the realized domain, before transferring
its value to the composed source alphabet. This is the inner-source-value normal form used in
the §18 satisfaction step: the value is exactly the faithful `L`-Hadamard symbol transported
back along the realized §9.4 source-domain equality. -/
theorem concreteInnerLeftCodeword_selectedPolynomial_innerValue_at_innerPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (P : (letI := realization.fieldF
      MvPolynomial (Fin composition.outer.target.dimension) realization.F))
    (hPdeg : (letI := realization.fieldF
      P.totalDegree ≤ composition.inner.source.rm.encodingDegree))
    (xy : composition.inner.sourceDomain.Point) : by
    let _ := realization.fieldF
    let _ := realization.fieldL
    exact
      (FunctionDomain.encodedToDecoded composition.inner.sourceDomain
          (realization.concreteInnerLeftCodeword P hPdeg)).1 xy =
        (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                  (realization.innerPointEquiv xy).1) P))
            (realization.innerPointEquiv xy).2) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let symbol : realization.L :=
    RMHadEncoder.hadEncode (K := realization.L)
      (realization.vecOf
        (MvPolynomial.eval
          (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
            (realization.innerPointEquiv xy).1) P))
      (realization.innerPointEquiv xy).2
  have hComposed :
      realization.composedValueEquiv
          ((FunctionDomain.encodedToDecoded composition.inner.sourceDomain
              (realization.concreteInnerLeftCodeword P hPdeg)).1 xy) =
        (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm symbol := by
    change
      realization.composedValueEquiv
          ((FunctionDomain.encodedToDecoded composition.inner.sourceDomain
              (realization.concreteInnerLeftCodeword P hPdeg)).1 xy) =
        (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                  (realization.innerPointEquiv xy).1) P))
            (realization.innerPointEquiv xy).2)
    exact realization.concreteInnerLeftCodeword_selectedPolynomial_at_innerPoint P hPdeg xy
  have hCode :
      realization.composedValueEquiv
          ((FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm symbol) =
        (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm symbol := by
    change
      realization.composedValueEquiv
          ((FunctionDomain.valueEquivOfEq realization.innerSourceDomain_eq_code).symm symbol) =
        (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm symbol
    exact realization.composedValueEquiv_code symbol
  exact realization.composedValueEquiv.injective (hComposed.trans hCode.symm)

/-- Evaluation of the concrete R2 inner-right codeword on the realized domain. This is the right
endpoint analogue of `concreteInnerLeftCodeword_selectedPolynomial_at_innerPoint`, stated
over the realized §9.4 inner source domain rather than the concrete code carrier. -/
theorem concreteInnerRightCodeword_selectedPolynomial_innerValue_at_innerPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (Q : (letI := realization.fieldF
      MvPolynomial (Fin composition.outer.target.dimension) realization.F))
    (hQdeg : (letI := realization.fieldF
      Q.totalDegree ≤ composition.inner.source.rm.encodingDegree))
    (xy : composition.inner.sourceDomain.Point) : by
    let _ := realization.fieldF
    let _ := realization.fieldL
    exact
      (FunctionDomain.encodedToDecoded composition.inner.sourceDomain
          (realization.concreteInnerRightCodeword Q hQdeg)).1 xy =
        (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                  (realization.innerPointEquiv xy).1) Q))
            (realization.innerPointEquiv xy).2) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  let actualEnc : composition.inner.sourceDomain.Encoded :=
    realization.concreteInnerRightCodeword Q hQdeg
  let actualDec : composition.inner.sourceDomain.Decoded :=
    FunctionDomain.encodedToDecoded composition.inner.sourceDomain actualEnc
  let codeDom : FunctionDomain := realization.innerCodeDomain
  let codeEnc : codeDom.Encoded :=
    ConcreteInnerRMHad.innerRightCodewordWithDegree2
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
      composition.outer.target.dimension
      composition.inner.source.rm.encodingDegree_le_decodingDegree
      realization.vecOf Q hQdeg
  let codeDec : codeDom.Decoded :=
    FunctionDomain.encodedToDecoded codeDom codeEnc
  let codePoint : codeDom.Point :=
    FunctionDomain.pointEquivOfEq realization.inner_sourceDomain_eq_code xy
  let targetPoint : Fin composition.outer.target.dimension → realization.F :=
    FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
      (realization.innerPointEquiv xy).1
  let query : Fin composition.inner.source.extensionDegree → realization.L :=
    (realization.innerPointEquiv xy).2
  let symbol : realization.L :=
    RMHadEncoder.hadEncode (K := realization.L)
      (realization.vecOf (MvPolynomial.eval targetPoint Q)) query
  have hPoint : (targetPoint, query) = codePoint := by
    change
      (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
          (realization.innerPointEquiv xy).1,
        (realization.innerPointEquiv xy).2) =
        FunctionDomain.pointEquivOfEq realization.innerSourceDomain_eq_code xy
    exact realization.innerPointEquiv_code xy
  have hDecCode : FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code
        actualDec = codeDec := by
    calc
      FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code actualDec =
          FunctionDomain.encodedToDecoded codeDom
            (FunctionDomain.encodedEquivOfEq realization.inner_sourceDomain_eq_code actualEnc) := by
            exact
              (FunctionDomain.encodedEquivOfEq_decoded
                realization.inner_sourceDomain_eq_code actualEnc).symm
      _ = codeDec := by
            change
              FunctionDomain.encodedToDecoded codeDom
                  (FunctionDomain.encodedEquivOfEq realization.inner_sourceDomain_eq_code
                    (realization.concreteInnerRightCodeword Q hQdeg)) =
                FunctionDomain.encodedToDecoded codeDom codeEnc
            rw [realization.concreteInnerRightCodeword_eq_code]
  have hDecodedAt :
      (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code actualDec).1
          codePoint =
        FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
          (actualDec.1 xy) := by
    rw [FunctionDomain.decodedEquivOfEq_apply]
    simp [codePoint]
  have hCodeAt : codeDec.1 codePoint = symbol := by
    rw [← hPoint]
    change
      (FunctionDomain.encodedToDecoded
          (ConcreteInnerRMHad.codeInnerDomWithDegree2
            (F := realization.F) (L := realization.L)
            (τ := composition.inner.source.extensionDegree)
            composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
            composition.outer.target.dimension
            composition.inner.source.rm.encodingDegree_le_decodingDegree
            realization.vecOf)
          (ConcreteInnerRMHad.innerRightCodewordWithDegree2
            (F := realization.F) (L := realization.L)
            (τ := composition.inner.source.extensionDegree)
            composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
            composition.outer.target.dimension
            composition.inner.source.rm.encodingDegree_le_decodingDegree
            realization.vecOf Q hQdeg)).1 (targetPoint, query) =
        symbol
    exact
      ConcreteInnerRMHad.innerRightCodewordWithDegree2_apply
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
        composition.outer.target.dimension
        composition.inner.source.rm.encodingDegree_le_decodingDegree
        realization.vecOf Q hQdeg (targetPoint, query)
  have hInnerValueCode :
      FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
          (actualDec.1 xy) = symbol := by
    have h1 : (FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code
        actualDec).1 codePoint = codeDec.1 codePoint := by rw [hDecCode]
    exact (hDecodedAt.symm.trans h1).trans hCodeAt
  calc
    actualDec.1 xy =
        (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
          (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code
            (actualDec.1 xy)) := by simp
    _ = (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm symbol := by
          rw [hInnerValueCode]

/-- Evaluation of the concrete R2 inner-right codeword on the realized domain, after transferring
the value to the composed source alphabet. -/
theorem concreteInnerRightCodeword_selectedPolynomial_at_innerPoint
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (Q : (letI := realization.fieldF
      MvPolynomial (Fin composition.outer.target.dimension) realization.F))
    (hQdeg : (letI := realization.fieldF
      Q.totalDegree ≤ composition.inner.source.rm.encodingDegree))
    (xy : composition.inner.sourceDomain.Point) : by
    let _ := realization.fieldF
    let _ := realization.fieldL
    exact
      realization.composedValueEquiv
          ((FunctionDomain.encodedToDecoded composition.inner.sourceDomain
              (realization.concreteInnerRightCodeword Q hQdeg)).1 xy) =
        (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                  (realization.innerPointEquiv xy).1) Q))
            (realization.innerPointEquiv xy).2) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let symbol : realization.L :=
    RMHadEncoder.hadEncode (K := realization.L)
      (realization.vecOf
        (MvPolynomial.eval
          (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
            (realization.innerPointEquiv xy).1) Q))
      (realization.innerPointEquiv xy).2
  have hInner :
      (FunctionDomain.encodedToDecoded composition.inner.sourceDomain
          (realization.concreteInnerRightCodeword Q hQdeg)).1 xy =
        (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm symbol := by
    change
      (FunctionDomain.encodedToDecoded composition.inner.sourceDomain
          (realization.concreteInnerRightCodeword Q hQdeg)).1 xy =
        (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                  (realization.innerPointEquiv xy).1) Q))
            (realization.innerPointEquiv xy).2)
    exact realization.concreteInnerRightCodeword_selectedPolynomial_innerValue_at_innerPoint
      Q hQdeg xy
  have hCode :
      realization.composedValueEquiv
          ((FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm symbol) =
        (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm symbol := by
    change
      realization.composedValueEquiv
          ((FunctionDomain.valueEquivOfEq realization.innerSourceDomain_eq_code).symm symbol) =
        (FunctionDomain.valueEquivOfEq realization.composedDomain_eq_code).symm symbol
    exact realization.composedValueEquiv_code symbol
  rw [hInner]
  exact hCode

/-- R2 `innerCodeword_consistency` over the realized §9.4 source domain from pointwise
equality of the two selected RM messages.  This is stronger than the representative-level
`P = Q` lemma: outer graph satisfaction gives equality of decoded target functions, and
therefore pointwise equality of the chosen RM representatives, without requiring those
representatives to be syntactically identical polynomials. -/
theorem concreteInnerCodeword_consistency_of_eval_eq
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (P Q : (letI := realization.fieldF
      MvPolynomial (Fin composition.outer.target.dimension) realization.F))
    (hPdeg : (letI := realization.fieldF
      P.totalDegree ≤ composition.inner.source.rm.encodingDegree))
    (hQdeg : (letI := realization.fieldF
      Q.totalDegree ≤ composition.inner.source.rm.encodingDegree))
    (hEval : (letI := realization.fieldF
      ∀ p : Fin composition.outer.target.dimension → realization.F,
        MvPolynomial.eval p P = MvPolynomial.eval p Q)) :
    realization.concreteInnerLeftCodeword P hPdeg =
      realization.concreteInnerRightCodeword Q hQdeg := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  apply (FunctionDomain.encodedEquivOfEq realization.inner_sourceDomain_eq_code).injective
  rw [realization.concreteInnerLeftCodeword_eq_code,
    realization.concreteInnerRightCodeword_eq_code]
  apply Subtype.ext
  funext xy
  cases xy with
  | mk p y =>
      change
        RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf (MvPolynomial.eval p P)) y =
          RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf (MvPolynomial.eval p Q)) y
      rw [hEval p]

/-- Edge-specialized R2 `innerCodeword_consistency` over the realized domains.  At a
satisfied outer edge, the concrete inner-left codeword built from the projected left target
message is the same encoded inner message as the concrete inner-right codeword built from
the right endpoint target message. -/
theorem concreteInnerCodeword_consistency_of_outerSatisfiedEdge
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (leftEnc rightEnc : composition.outer.targetDomain.Encoded)
    (hEval : (letI := realization.fieldF
      ∀ p : Fin composition.outer.target.dimension → realization.F,
        MvPolynomial.eval p (realization.outerTargetSelectedPolynomialEnc leftEnc) =
          MvPolynomial.eval p (realization.outerTargetSelectedPolynomialEnc rightEnc))) :
    realization.concreteInnerLeftCodeword
        (realization.outerTargetSelectedPolynomialEnc leftEnc)
        (realization.outerTargetSelectedPolynomialEnc_degree leftEnc) =
      realization.concreteInnerRightCodeword
        (realization.outerTargetSelectedPolynomialEnc rightEnc)
        (realization.outerTargetSelectedPolynomialEnc_degree rightEnc) := by
  let _ := realization.fieldF
  exact realization.concreteInnerCodeword_consistency_of_eval_eq
    (realization.outerTargetSelectedPolynomialEnc leftEnc)
    (realization.outerTargetSelectedPolynomialEnc rightEnc)
    (realization.outerTargetSelectedPolynomialEnc_degree leftEnc)
    (realization.outerTargetSelectedPolynomialEnc_degree rightEnc) hEval

/-- A satisfied outer left assignment supplies the paper's node-value table for the
Def-7.5 `leafEvalOf` table.

This is the forward direction of the reader law
`sat a σ ↔ TreeConsistent (leafEvalOf σ)`, unpacked into the node assignment used
by the §18 satisfaction transfer. -/
theorem outerSat_leafEval_nodeValues
    {composition : Section18CompositionInput}
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (σ : (composition.outer.instanceOf tuple).SigmaA.Decoded)
    (hSat : (composition.outer.instanceOf tuple).evalGraph.graph.sat a_out σ) :
    ∃ nodeValOuter :
        (composition.outerTree.treeShape tuple a_out).Node → composition.outer.targetDomain.Value,
      ∀ (leaf : (composition.outerTree.treeShape tuple a_out).Leaf)
        (h : Fin (composition.outerTree.treeShape tuple a_out).depth),
        composition.outerTree.leafEvalOf tuple a_out σ leaf h =
          nodeValOuter
            ((composition.outerTree.treeShape tuple a_out).nodeAt leaf
              ⟨h.1, Nat.lt_succ_of_lt h.2⟩) := by
  exact (composition.outerTree.sat_treeSat_iff tuple a_out σ).mp hSat

/-- The Def-7.5(2) label-fiber regularity supplies a concrete graph label above every
reader label.

For fixed `a_out`, the fiber of outgoing edges whose graph label maps to a given
`ξ_out : Ω_out` has positive cardinality (`outLabelMultiplicity_pos`), so choosing one edge
and taking its graph label gives a section of `readerOmega`. -/
noncomputable def outerTree_readerOmegaFiberEdge
    {composition : Section18CompositionInput}
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (ξ_out : composition.outerTree.Omega) :
    {e_out : {e_out : (composition.outer.instanceOf tuple).evalGraph.graph.Edge //
        (composition.outer.instanceOf tuple).evalGraph.graph.left e_out = a_out} //
      composition.outerTree.readerOmega tuple
        ((composition.outer.instanceOf tuple).evalGraph.graph.label e_out.1) = ξ_out} := by
  classical
  let fiber :=
    {e_out : {e_out : (composition.outer.instanceOf tuple).evalGraph.graph.Edge //
        (composition.outer.instanceOf tuple).evalGraph.graph.left e_out = a_out} //
      composition.outerTree.readerOmega tuple
        ((composition.outer.instanceOf tuple).evalGraph.graph.label e_out.1) = ξ_out}
  have hcard : Fintype.card fiber = composition.outerTree.outLabelMultiplicity :=
    composition.outerTree.outLabelFiber_card tuple a_out ξ_out
  have hcard_pos : 0 < Fintype.card fiber := by
    rw [hcard]
    exact composition.outerTree.outLabelMultiplicity_pos
  exact Classical.choice (Fintype.card_pos_iff.mp hcard_pos)

/-- The chosen graph label above a reader label `ξ_out`, obtained by choosing an outgoing
edge in the Def-7.5 label fiber and taking its graph label. -/
noncomputable def outerTree_readerOmegaSection
    {composition : Section18CompositionInput}
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (ξ_out : composition.outerTree.Omega) :
    (composition.outer.instanceOf tuple).evalGraph.graph.Omega :=
  (composition.outer.instanceOf tuple).evalGraph.graph.label
    (outerTree_readerOmegaFiberEdge tuple a_out ξ_out).1.1

/-- The chosen graph-label representative maps back to its reader label. -/
theorem outerTree_readerOmegaSection_spec
    {composition : Section18CompositionInput}
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (ξ_out : composition.outerTree.Omega) :
    composition.outerTree.readerOmega tuple
      (outerTree_readerOmegaSection tuple a_out ξ_out) = ξ_out := by
  exact (outerTree_readerOmegaFiberEdge tuple a_out ξ_out).2

/-- The §18 label-fiber projection invariant: for every outer tuple, left vertex `a_out` and left
assignment `σ`, two graph labels with the same reader label give the same graph projection of `σ`.

After §13 regularization several outgoing edges of a fixed left vertex can share the
same reader label, but the graph-label type itself is still identified with the reader
leaf set. Naming the projection invariant keeps the §18 codeword and reading proofs stated in
terms of reader labels; `section18ProjectionFiberInvariant_of_readerOmega_injective` proves
it from the tree-reader identification. -/
def Section18ProjectionFiberInvariant (composition : Section18CompositionInput) : Prop :=
  ∀ (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (σ : (composition.outer.instanceOf tuple).SigmaA.Decoded)
    (ξ ξ' : (composition.outer.instanceOf tuple).evalGraph.graph.Omega),
    composition.outerTree.readerOmega tuple ξ =
        composition.outerTree.readerOmega tuple ξ' →
      (composition.outer.instanceOf tuple).evalGraph.graph.proj a_out σ ξ =
        (composition.outer.instanceOf tuple).evalGraph.graph.proj a_out σ ξ'

/-- Every §18 composition has projection-fiber invariance.
The outer tree reader records that `readerOmega` identifies graph labels with reader labels.
Hence two graph labels in the same reader-label fiber are the same graph label, and their graph
projections agree by rewriting. -/
theorem section18ProjectionFiberInvariant_of_readerOmega_injective
    (composition : Section18CompositionInput) :
    Section18ProjectionFiberInvariant composition := by
  intro tuple a_out σ ξ ξ' hξ
  have hlabel : ξ = ξ' := composition.outerTree.readerOmega_injective tuple hξ
  rw [hlabel]

/-- In the multiplicity-one case, the Def-7.5 reader-label representative above an
edge's reader label is the edge's own graph label.
This is a special case proved by finite-fiber uniqueness. The general §13-reduced case follows
from reader-label injectivity (`section18ProjectionFiberInvariant_of_readerOmega_injective`) and
does not need `outLabelMultiplicity = 1`. -/
theorem outerTree_readerOmegaSection_eq_edgeLabel_of_outLabelMultiplicity_eq_one
    {composition : Section18CompositionInput}
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (hMult : composition.outerTree.outLabelMultiplicity = 1)
    (e_out : (composition.outer.instanceOf tuple).evalGraph.graph.Edge) :
    outerTree_readerOmegaSection tuple
        ((composition.outer.instanceOf tuple).evalGraph.graph.left e_out)
        (composition.outerTree.readerOmega tuple
          ((composition.outer.instanceOf tuple).evalGraph.graph.label e_out)) =
      (composition.outer.instanceOf tuple).evalGraph.graph.label e_out := by
  classical
  let G := (composition.outer.instanceOf tuple).evalGraph.graph
  let ξ_out := composition.outerTree.readerOmega tuple (G.label e_out)
  let fiber :=
    {edge : {edge : G.Edge // G.left edge = G.left e_out} //
      composition.outerTree.readerOmega tuple (G.label edge.1) = ξ_out}
  have hcardFiber :
      Fintype.card fiber = composition.outerTree.outLabelMultiplicity := by
    change Fintype.card
        {edge : {edge : G.Edge // G.left edge = G.left e_out} //
          composition.outerTree.readerOmega tuple (G.label edge.1) = ξ_out} =
      composition.outerTree.outLabelMultiplicity
    exact composition.outerTree.outLabelFiber_card tuple (G.left e_out) ξ_out
  have hcard : Fintype.card fiber = 1 := by
    rw [hcardFiber, hMult]
  have hcardLe : Fintype.card fiber ≤ 1 := by
    rw [hcard]
  have : Subsingleton fiber :=
    Fintype.card_le_one_iff_subsingleton.mp hcardLe
  let chosen : fiber := outerTree_readerOmegaFiberEdge tuple (G.left e_out) ξ_out
  let actual : fiber := ⟨⟨e_out, rfl⟩, rfl⟩
  have hChosenActual : chosen = actual := Subsingleton.elim chosen actual
  have hLabel : G.label chosen.1.1 = G.label actual.1.1 :=
    congrArg (fun edge : fiber => G.label edge.1.1) hChosenActual
  change G.label (outerTree_readerOmegaFiberEdge tuple (G.left e_out) ξ_out).1.1 =
    G.label e_out
  exact hLabel

/-- The Def-7.5(2) label-fiber regularity supplies a concrete graph-label section
above every reader label. -/
theorem outerTree_exists_readerOmega_section
    {composition : Section18CompositionInput}
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A) :
    ∃ labelOf : composition.outerTree.Omega →
        (composition.outer.instanceOf tuple).evalGraph.graph.Omega,
      ∀ ξ_out : composition.outerTree.Omega,
        composition.outerTree.readerOmega tuple (labelOf ξ_out) = ξ_out := by
  exact ⟨outerTree_readerOmegaSection tuple a_out,
    outerTree_readerOmegaSection_spec tuple a_out⟩

/-- The §18 inner-left codeword obtained from the composed message by selecting a graph-label
representative above the reader label `ξ_out`.
This is the paper's left codeword `C_{A_in}(a_out, ξ_out)` in terms of graph labels: the
representative is chosen from the Def-7.5 label fiber, the outer assignment is the one produced by
the §9.3 encoder from the composed message, and the target message is then encoded as an
RM-Hadamard inner source codeword. -/
noncomputable def concreteInnerLeftCodewordOfReaderOmega
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (ξ_out : composition.outerTree.Omega) :
    composition.inner.sourceDomain.Encoded := by
  let _ := realization.fieldF
  let G := (composition.outer.instanceOf tuple).evalGraph.graph
  -- Def-7.5 label-fiber edge above the reader label `ξ_out`, with `left = a_out`.  At this
  -- §9.3-encoded edge the projection is `encodedToDecoded (C_{B_out}(right e))`, so the
  -- encoded left message is the encoded right endpoint message.
  let e_fiber := (outerTree_readerOmegaFiberEdge tuple a_out ξ_out).1.1
  let target := realization.concreteOuterEncodedCBOfComposed f tuple (G.right e_fiber)
  exact
    realization.concreteInnerLeftCodeword
      (realization.outerTargetSelectedPolynomialEnc target)
      (realization.outerTargetSelectedPolynomialEnc_degree target)

/-- The §18 inner-right codeword obtained from the composed message and an outer
right endpoint. -/
noncomputable def concreteInnerRightCodewordOfComposed
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (b_out : (composition.outer.instanceOf tuple).evalGraph.graph.B) :
    composition.inner.sourceDomain.Encoded := by
  let _ := realization.fieldF
  let target := realization.concreteOuterEncodedCBOfComposed f tuple b_out
  exact
    realization.concreteInnerRightCodeword
      (realization.outerTargetSelectedPolynomialEnc target)
      (realization.outerTargetSelectedPolynomialEnc_degree target)

/-- R2 satisfaction transfer over the realized §9.4 source domain.
Suppose the selected outer target messages for a fixed outer left vertex have an `F`-valued node
table on the outer satisfiability tree: along every leaf `ξ_out` and depth `h`, the selected RM
target codeword evaluates at the path point `P_{a,ξ}(h)` to the stored node value. Then the
concrete inner-left RM-Hadamard codewords have the corresponding `L`-Hadamard node table at the
transported path points `(P_{a,ξ}(h), y)`.
This is the paper's §18 satisfaction algebra over the §9.3/§9.4 domains. The hypothesis is the
outer node table `nodeValOuter`, not the inner Hadamard table. -/
theorem concreteInnerLeftCodeword_satisfaction_of_outerNodeValues
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (projected : composition.outerTree.Omega → composition.outer.targetDomain.Encoded)
    (y : Fin composition.inner.source.extensionDegree → realization.L)
    (nodeValOuter :
      (composition.outerTree.treeShape tuple a_out).Node → composition.outer.targetDomain.Value)
    (hNodeOuter :
      ∀ (ξ_out : composition.outerTree.Omega) (h : Fin composition.outer.params.depth),
        (projected ξ_out).1
            (composition.outerTree.pointSpec tuple a_out
              (composition.outerTree.omegaToLeaf tuple a_out ξ_out) h) =
          nodeValOuter
            ((composition.outerTree.treeShape tuple a_out).nodeAt
              (composition.outerTree.omegaToLeaf tuple a_out ξ_out)
              ⟨h.1, by
                rw [composition.outerTree.treeShape_depth_eq tuple a_out]
                exact Nat.lt_succ_of_lt h.2⟩)) :
    ∃ nodeVal :
        (composition.outerTree.treeShape tuple a_out).Node → composition.inner.sourceDomain.Value,
      ∀ (ξ_out : composition.outerTree.Omega) (h : Fin composition.outer.params.depth),
        (FunctionDomain.encodedToDecoded composition.inner.sourceDomain
            (realization.concreteInnerLeftCodeword
              (realization.outerTargetSelectedPolynomialEnc (projected ξ_out))
              (realization.outerTargetSelectedPolynomialEnc_degree (projected ξ_out)))).1
          (realization.innerPointEquiv.symm
            (composition.outerTree.pointSpec tuple a_out
              (composition.outerTree.omegaToLeaf tuple a_out ξ_out) h, y)) =
          nodeVal
            ((composition.outerTree.treeShape tuple a_out).nodeAt
              (composition.outerTree.omegaToLeaf tuple a_out ξ_out)
              ⟨h.1, by
                rw [composition.outerTree.treeShape_depth_eq tuple a_out]
                exact Nat.lt_succ_of_lt h.2⟩) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let nodeVal :
      (composition.outerTree.treeShape tuple a_out).Node →
        composition.inner.sourceDomain.Value :=
    fun node =>
      (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
        (RMHadEncoder.hadEncode (K := realization.L)
          (realization.vecOf
            (FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode
              (nodeValOuter node))) y)
  refine ⟨nodeVal, ?_⟩
  intro ξ_out h
  let leaf := composition.outerTree.omegaToLeaf tuple a_out ξ_out
  let depth :
      Fin ((composition.outerTree.treeShape tuple a_out).depth + 1) :=
    ⟨h.1, by
      rw [composition.outerTree.treeShape_depth_eq tuple a_out]
      exact Nat.lt_succ_of_lt h.2⟩
  let node := (composition.outerTree.treeShape tuple a_out).nodeAt leaf depth
  let pathPoint := composition.outerTree.pointSpec tuple a_out leaf h
  let innerPoint := realization.innerPointEquiv.symm (pathPoint, y)
  let targetValue :=
    FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode (nodeValOuter node)
  let poly := realization.outerTargetSelectedPolynomialEnc (projected ξ_out)
  let hpolyDeg := realization.outerTargetSelectedPolynomialEnc_degree (projected ξ_out)
  have hInnerPoint :
      realization.innerPointEquiv innerPoint = (pathPoint, y) := by
    simp [innerPoint]
  have hLeft :
      (FunctionDomain.encodedToDecoded composition.inner.sourceDomain
          (realization.concreteInnerLeftCodeword poly hpolyDeg)).1 innerPoint =
        (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode pathPoint)
                poly)) y) := by
    have hEval :=
      realization.concreteInnerLeftCodeword_selectedPolynomial_innerValue_at_innerPoint
        poly hpolyDeg innerPoint
    change
      (FunctionDomain.encodedToDecoded composition.inner.sourceDomain
          (realization.concreteInnerLeftCodeword poly hpolyDeg)).1 innerPoint =
        (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
                  (realization.innerPointEquiv innerPoint).1)
                poly))
            (realization.innerPointEquiv innerPoint).2) at hEval
    rw [hInnerPoint] at hEval
    exact hEval
  have hOuterAtPath :
      (projected ξ_out).1 pathPoint = nodeValOuter node := by
    simpa [leaf, depth, node, pathPoint] using hNodeOuter ξ_out h
  have hSelectedAtPath :
      MvPolynomial.eval
          (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode pathPoint)
          poly =
        targetValue := by
    have hSelectedDomain :
        (FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
            (MvPolynomial.eval
              (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode pathPoint)
              poly) =
          (projected ξ_out).1 pathPoint := by
      change
        (FunctionDomain.valueEquivOfEq realization.outerTargetDomain_eq_rmCode).symm
            (MvPolynomial.eval
              (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode pathPoint)
              (realization.outerTargetSelectedPolynomialEnc (projected ξ_out))) =
          (projected ξ_out).1 pathPoint
      exact realization.outerTargetSelectedPolynomialEnc_eval_at_domainPoint
        (projected ξ_out) pathPoint
    exact ((FunctionDomain.valueEquivOfEq
        realization.outerTargetDomain_eq_rmCode).apply_symm_apply _).symm.trans
      ((congrArg _ hSelectedDomain).trans (congrArg _ hOuterAtPath))
  have hFinal :
      (FunctionDomain.encodedToDecoded composition.inner.sourceDomain
          (realization.concreteInnerLeftCodeword poly hpolyDeg)).1 innerPoint =
        nodeVal node := by
    rw [hLeft]
    change
      (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf
              (MvPolynomial.eval
                (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode pathPoint)
                poly)) y) =
        (FunctionDomain.valueEquivOfEq realization.inner_sourceDomain_eq_code).symm
          (RMHadEncoder.hadEncode (K := realization.L)
            (realization.vecOf targetValue) y)
    rw [hSelectedAtPath]
  simpa [leaf, depth, node, pathPoint, innerPoint, poly, hpolyDeg] using hFinal

/-- R2 satisfaction transfer from a satisfied outer assignment.
The outer reader's `sat_treeSat_iff` provides the node table for `leafEvalOf`. If the selected
target messages are the codewords whose evaluations define that `leafEvalOf` table at the ancestor
points `P_{a,ξ}(h)`, the RM-Hadamard algebra constructs the inner node table required by §18. The
remaining hypothesis is this leaf-evaluation alignment; no inner table is assumed. -/
theorem concreteInnerLeftCodeword_satisfaction_of_outerSatLeafEval
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (σ : (composition.outer.instanceOf tuple).SigmaA.Decoded)
    (projected : composition.outerTree.Omega → composition.outer.targetDomain.Encoded)
    (y : Fin composition.inner.source.extensionDegree → realization.L)
    (hSat : (composition.outer.instanceOf tuple).evalGraph.graph.sat a_out σ)
    (hLeafEval :
      ∀ (ξ_out : composition.outerTree.Omega) (h : Fin composition.outer.params.depth),
        (projected ξ_out).1
            (composition.outerTree.pointSpec tuple a_out
              (composition.outerTree.omegaToLeaf tuple a_out ξ_out) h) =
          composition.outerTree.leafEvalOf tuple a_out σ
            (composition.outerTree.omegaToLeaf tuple a_out ξ_out)
            ⟨h.1, by
              rw [composition.outerTree.treeShape_depth_eq tuple a_out]
              exact h.2⟩) :
    ∃ nodeVal :
        (composition.outerTree.treeShape tuple a_out).Node → composition.inner.sourceDomain.Value,
      ∀ (ξ_out : composition.outerTree.Omega) (h : Fin composition.outer.params.depth),
        (FunctionDomain.encodedToDecoded composition.inner.sourceDomain
            (realization.concreteInnerLeftCodeword
              (realization.outerTargetSelectedPolynomialEnc (projected ξ_out))
              (realization.outerTargetSelectedPolynomialEnc_degree (projected ξ_out)))).1
          (realization.innerPointEquiv.symm
            (composition.outerTree.pointSpec tuple a_out
              (composition.outerTree.omegaToLeaf tuple a_out ξ_out) h, y)) =
          nodeVal
            ((composition.outerTree.treeShape tuple a_out).nodeAt
              (composition.outerTree.omegaToLeaf tuple a_out ξ_out)
              ⟨h.1, by
                rw [composition.outerTree.treeShape_depth_eq tuple a_out]
                exact Nat.lt_succ_of_lt h.2⟩) := by
  obtain ⟨nodeValOuter, hNodeValOuter⟩ :=
    outerSat_leafEval_nodeValues (composition := composition) tuple a_out σ hSat
  have hNodeOuter :
      ∀ (ξ_out : composition.outerTree.Omega) (h : Fin composition.outer.params.depth),
        (projected ξ_out).1
            (composition.outerTree.pointSpec tuple a_out
              (composition.outerTree.omegaToLeaf tuple a_out ξ_out) h) =
          nodeValOuter
            ((composition.outerTree.treeShape tuple a_out).nodeAt
              (composition.outerTree.omegaToLeaf tuple a_out ξ_out)
              ⟨h.1, by
                rw [composition.outerTree.treeShape_depth_eq tuple a_out]
                exact Nat.lt_succ_of_lt h.2⟩) := by
    intro ξ_out h
    let leaf := composition.outerTree.omegaToLeaf tuple a_out ξ_out
    let hTree : Fin (composition.outerTree.treeShape tuple a_out).depth :=
      ⟨h.1, by
        rw [composition.outerTree.treeShape_depth_eq tuple a_out]
        exact h.2⟩
    calc
      (projected ξ_out).1
          (composition.outerTree.pointSpec tuple a_out
            (composition.outerTree.omegaToLeaf tuple a_out ξ_out) h) =
        composition.outerTree.leafEvalOf tuple a_out σ
          (composition.outerTree.omegaToLeaf tuple a_out ξ_out)
          ⟨h.1, by
            rw [composition.outerTree.treeShape_depth_eq tuple a_out]
            exact h.2⟩ := hLeafEval ξ_out h
      _ =
        nodeValOuter
          ((composition.outerTree.treeShape tuple a_out).nodeAt leaf
            ⟨hTree.1, Nat.lt_succ_of_lt hTree.2⟩) := by
          simpa [leaf, hTree] using hNodeValOuter leaf hTree
      _ =
        nodeValOuter
          ((composition.outerTree.treeShape tuple a_out).nodeAt
            (composition.outerTree.omegaToLeaf tuple a_out ξ_out)
            ⟨h.1, by
              rw [composition.outerTree.treeShape_depth_eq tuple a_out]
              exact Nat.lt_succ_of_lt h.2⟩) := by
          simp [leaf, hTree]
  exact
    realization.concreteInnerLeftCodeword_satisfaction_of_outerNodeValues
      tuple a_out projected y nodeValOuter hNodeOuter

/-- Edge-specialized R2 reading consistency over the realized domains. The inner-left
codeword is the concrete RM-Hadamard codeword of the selected outer projection, evaluated
at the Section 18 vertex queried point
`innerPointEquiv.symm (targetEvalPoints b q, y)`. Under the outer
`SatisfiesEdgeUnder` and `EdgeReadsUnder` hypotheses, this value is exactly the value of
`messageTransport fout` at the corresponding composed tuple point. -/
theorem concreteInnerLeftCodeword_outerRead_messageTransport_at_composedTuple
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
    (leftEnc : composition.outer.targetDomain.Encoded)
    (hLeftEnc :
      FunctionDomain.encodedToDecoded composition.outer.targetDomain leftEnc =
        CB ((composition.outer.instanceOf
          (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.right e))
    (j : Fin composition.outer.tupleArity) : by
    let _ := realization.fieldF
    let _ := realization.fieldL
    let tuple := fun i j => (realization.composedPointEquiv (tupleD i j)).1
    let G := (composition.outer.instanceOf tuple).evalGraph
    let xy := tupleD (G.tupleIndex (G.graph.right e)) j
    let y := (realization.composedPointEquiv xy).2
    let innerPoint := realization.innerPointEquiv.symm
      (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j, y)
    exact
      realization.composedValueEquiv
          ((FunctionDomain.encodedToDecoded composition.inner.sourceDomain
              (realization.concreteInnerLeftCodeword
                (realization.outerTargetSelectedPolynomialEnc leftEnc)
                (realization.outerTargetSelectedPolynomialEnc_degree leftEnc))
            ).1 innerPoint) =
        (realization.concreteMessageTransport fout).1 xy := by
  -- Encoded reading transport. The inner-left codeword value at `innerPoint` is put in Hadamard
  -- normal form; `hLeftEnc` and edge satisfaction identify the selected encoded polynomial with
  -- the projection-selected one, and the §9.3 read-forcing transport concludes.
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  dsimp only
  let tuple := fun i j => (realization.composedPointEquiv (tupleD i j)).1
  let G := (composition.outer.instanceOf tuple).evalGraph
  let xy := tupleD (G.tupleIndex (G.graph.right e)) j
  let y := (realization.composedPointEquiv xy).2
  let innerPoint := realization.innerPointEquiv.symm
    (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j, y)
  -- 1. Hadamard normal form of the inner-left codeword value at `innerPoint`.
  have hval :=
    realization.concreteInnerLeftCodeword_selectedPolynomial_at_innerPoint
      (realization.outerTargetSelectedPolynomialEnc leftEnc)
      (realization.outerTargetSelectedPolynomialEnc_degree leftEnc) innerPoint
  have hIP : realization.innerPointEquiv innerPoint =
      (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j, y) := by
    rw [Equiv.apply_symm_apply]
  rw [hIP] at hval
  show realization.composedValueEquiv
      ((FunctionDomain.encodedToDecoded composition.inner.sourceDomain
          (realization.concreteInnerLeftCodeword
            (realization.outerTargetSelectedPolynomialEnc leftEnc)
            (realization.outerTargetSelectedPolynomialEnc_degree leftEnc))).1 innerPoint) =
    (realization.concreteMessageTransport fout).1 xy
  rw [hval]
  -- 2. Relate the selected encoded polynomial's value to the decoded projection-selected one.
  have hProj :
      G.graph.proj (G.graph.left e) (CA (G.graph.left e)) (G.graph.label e) =
        CB (G.graph.right e) := hSat.2
  have hEvalBridge :
      ∀ p : Fin composition.outer.target.dimension → realization.F,
        MvPolynomial.eval p (realization.outerTargetSelectedPolynomialEnc leftEnc) =
          MvPolynomial.eval p
            (realization.outerTargetSelectedPolynomial
              (G.graph.proj (G.graph.left e) (CA (G.graph.left e)) (G.graph.label e))) := by
    intro p
    rw [realization.outerTargetSelectedPolynomialEnc_eval_eq_decoded leftEnc p, hLeftEnc, hProj]
  -- 3. Apply the §9.3 read-forcing transport.
  have hread :=
    realization.outerSatisfiedRead_selectedProjection_messageTransport_at_composedTuple
      tupleD CA CB e fout hSat hRead j
  rw [hEvalBridge (FunctionDomain.pointEquivOfEq realization.outerTargetDomain_eq_rmCode
    (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j))]
  exact hread

/-- R2 inner-codeword consistency specialized to the outer completeness assignment induced by an
encoded composed RM-Hadamard message.
This connects the §9.3 outer encoder to the §18 codeword geometry: the edge-specialized R2
algebra is applied with the `CA`/`CB` of that assignment. -/
theorem concreteInnerCodeword_consistency_of_composedEncodingEdge
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (e : (composition.outer.instanceOf tuple).evalGraph.graph.Edge) : by
    let _ := realization.fieldF
    let G := (composition.outer.instanceOf tuple).evalGraph
    let CBenc := realization.concreteOuterEncodedCBOfComposed f tuple
    exact
      realization.concreteInnerLeftCodeword
          (realization.outerTargetSelectedPolynomialEnc (CBenc (G.graph.right e)))
          (realization.outerTargetSelectedPolynomialEnc_degree (CBenc (G.graph.right e))) =
        realization.concreteInnerRightCodeword
          (realization.outerTargetSelectedPolynomialEnc (CBenc (G.graph.right e)))
          (realization.outerTargetSelectedPolynomialEnc_degree (CBenc (G.graph.right e))) := by
  let _ := realization.fieldF
  let G := (composition.outer.instanceOf tuple).evalGraph
  let CBenc := realization.concreteOuterEncodedCBOfComposed f tuple
  -- Both sides are the same encoded right message
  -- `C_{B_out}(right e)`; consistency is the encoded eval-eq primitive with `leftEnc = rightEnc`.
  exact realization.concreteInnerCodeword_consistency_of_outerSatisfiedEdge
    (CBenc (G.graph.right e)) (CBenc (G.graph.right e)) (fun _ => rfl)

/-- R2 reading consistency specialized to the outer completeness assignment induced
by an encoded composed RM-Hadamard message.

The proof first invokes the edge/read theorem with the §9.3 outer encoded assignment and
then uses `concreteMessageTransport_outerSourceEncodedOfComposed` to replace the auxiliary
transported outer RM message by the original composed codeword `f`. -/
theorem concreteInnerLeftCodeword_reading_of_composedEncodingEdge
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tupleD : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      realization.composedDomain.Point)
    (e : (composition.outer.instanceOf
        (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.Edge)
    (j : Fin composition.outer.tupleArity) : by
    let _ := realization.fieldF
    let _ := realization.fieldL
    let tuple := fun i j => (realization.composedPointEquiv (tupleD i j)).1
    let G := (composition.outer.instanceOf tuple).evalGraph
    let CBenc := realization.concreteOuterEncodedCBOfComposed f tuple
    let xy := tupleD (G.tupleIndex (G.graph.right e)) j
    let y := (realization.composedPointEquiv xy).2
    let innerPoint := realization.innerPointEquiv.symm
      (composition.outerTree.targetEvalPoints tuple (G.graph.right e) j, y)
    exact
      realization.composedValueEquiv
          ((FunctionDomain.encodedToDecoded composition.inner.sourceDomain
              (realization.concreteInnerLeftCodeword
                (realization.outerTargetSelectedPolynomialEnc (CBenc (G.graph.right e)))
                (realization.outerTargetSelectedPolynomialEnc_degree (CBenc (G.graph.right e))))
            ).1 innerPoint) =
        f.1 xy := by
  -- Encoded reading at a satisfied edge. The left codeword is built from the encoded
  -- right message `C_{B_out}(right e)`; conclude by the encoded reading transport with
  -- `leftEnc = CBenc(right e)` (so `hLeftEnc` is `rfl`: `CB(right e) = encodedToDecoded CBenc`),
  -- then `concreteMessageTransport fout = encodedToDecoded f`.
  let _ := realization.fieldF
  let _ := realization.fieldL
  let tuple := fun i j => (realization.composedPointEquiv (tupleD i j)).1
  let G := (composition.outer.instanceOf tuple).evalGraph.graph
  let CA := realization.concreteOuterCAOfComposed f tuple
  let CB := realization.concreteOuterCBOfComposed f tuple
  let CBenc := realization.concreteOuterEncodedCBOfComposed f tuple
  let fout := FunctionDomain.encodedToDecoded composition.outer.sourceDomain
    (realization.concreteOuterSourceEncodedOfComposed f)
  have hSatE : G.SatisfiesEdgeUnder CA CB e :=
    (realization.concreteOuterEncoding_satisfies_reads_of_composed f tuple e).1
  have hReadE : (composition.outer.instanceOf tuple).evalGraph.EdgeReadsUnder CA CB e fout :=
    (realization.concreteOuterEncoding_satisfies_reads_of_composed f tuple e).2
  have hLeftEnc :
      FunctionDomain.encodedToDecoded composition.outer.targetDomain (CBenc (G.right e)) =
        CB (G.right e) := rfl
  have hbase :=
    realization.concreteInnerLeftCodeword_outerRead_messageTransport_at_composedTuple
      tupleD CA CB e fout hSatE hReadE (CBenc (G.right e)) hLeftEnc j
  have hmt :
      realization.concreteMessageTransport fout =
        FunctionDomain.encodedToDecoded realization.composedDomain f :=
    realization.concreteMessageTransport_outerSourceEncodedOfComposed f
  rw [hmt] at hbase
  exact hbase
/-- R2 satisfaction consistency for the reader-label representative chosen by
`outerTree_readerOmegaSection`.
This is exactly the shape of `Section18Geometry.satisfaction_consistency` for the
representative-based left codeword `concreteInnerLeftCodewordOfReaderOmega`: it does not return
an existential `labelOf`, because the Def-7.5 label-fiber choice is fixed by
`outerTree_readerOmegaFiberEdge`. -/
theorem concreteInnerLeftCodeword_satisfaction_of_composedEncoding_chosenSection
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (a_out : (composition.outer.instanceOf tuple).evalGraph.graph.A)
    (y : Fin composition.inner.source.extensionDegree → realization.L) :
    ∃ nodeVal :
        (composition.outerTree.treeShape tuple a_out).Node →
          composition.inner.sourceDomain.Value,
      ∀ (ξ_out : composition.outerTree.Omega) (h : Fin composition.outer.params.depth),
        (FunctionDomain.encodedToDecoded composition.inner.sourceDomain
            (realization.concreteInnerLeftCodewordOfReaderOmega f tuple a_out ξ_out)).1
          (realization.innerPointEquiv.symm
            (composition.outerTree.pointSpec tuple a_out
              (composition.outerTree.omegaToLeaf tuple a_out ξ_out) h, y)) =
          nodeVal
            ((composition.outerTree.treeShape tuple a_out).nodeAt
              (composition.outerTree.omegaToLeaf tuple a_out ξ_out)
              ⟨h.1, by
                rw [composition.outerTree.treeShape_depth_eq tuple a_out]
                exact Nat.lt_succ_of_lt h.2⟩) := by
  -- By definition `concreteInnerLeftCodewordOfReaderOmega f tuple a_out ξ_out` is the inner-left
  -- codeword of the encoded right message at the fiber edge above `ξ_out`. The node-table
  -- hypothesis of `concreteInnerLeftCodeword_satisfaction_of_outerNodeValues` is the §9.3
  -- fiber-edge identity `outerChosenCB_pointSpec_eq_leafEvalOf`; the encoded assignments
  -- `concreteOuterEncodedC{A,B}OfComposed` are the `outerChosenC{A,B}` ones by `rfl` (same
  -- `Classical.choose` chooser).
  let _ := realization.fieldF
  let G := (composition.outer.instanceOf tuple).evalGraph.graph
  let CBenc := realization.concreteOuterEncodedCBOfComposed f tuple
  -- The §9.3 outer A-side completeness assignment at `a_out`, which is `sat`.
  let σ : (composition.outer.instanceOf tuple).SigmaA.Decoded :=
    realization.concreteOuterCAOfComposed f tuple a_out
  have hSat : G.sat a_out σ :=
    realization.concreteOuterEncoding_sat_left_of_composed f tuple a_out
  -- The §9.3 node-value table for the outer leaf-evaluation table.
  obtain ⟨nodeValOuter, hNodeTable⟩ := outerSat_leafEval_nodeValues tuple a_out σ hSat
  have hsat :=
    realization.concreteInnerLeftCodeword_satisfaction_of_outerNodeValues tuple a_out
      (fun ξ_out => CBenc (G.right (outerTree_readerOmegaFiberEdge tuple a_out ξ_out).1.1)) y
      nodeValOuter ?_
  · exact hsat
  · -- the encoded fiber-edge right message reads the node table along the path
    intro ξ_out h
    -- The fiber edge above the reader label `ξ_out`, with `left = a_out` and reader-label `ξ_out`.
    set efib := (outerTree_readerOmegaFiberEdge tuple a_out ξ_out).1 with hefib
    have hLeft : G.left efib.1 = a_out := efib.2
    have hLabel :
        composition.outerTree.readerOmega tuple (G.label efib.1) = ξ_out :=
      (outerTree_readerOmegaFiberEdge tuple a_out ξ_out).2
    let h' : Fin (composition.outerTree.treeShape tuple a_out).depth :=
      ⟨h.1, by rw [composition.outerTree.treeShape_depth_eq tuple a_out]; exact h.2⟩
    -- The §9.3 fiber-edge identity: the chosen right message at the fiber edge reads `leafEvalOf`.
    -- `outerChosenCB … = CBenc` and `outerChosenCA … = concreteOuterEncodedCAOfComposed`
    -- by `rfl`; rewrite the leaf and reader-label to `ξ_out`.
    have hkey :
        (FunctionDomain.encodedToDecoded composition.outer.targetDomain
              (CBenc (G.right efib.1))).1
            (composition.outerTree.pointSpec tuple a_out
              (composition.outerTree.omegaToLeaf tuple a_out ξ_out) h) =
          composition.outerTree.leafEvalOf tuple a_out σ
            (composition.outerTree.omegaToLeaf tuple a_out ξ_out) h' := by
      have hk :=
        outerChosenCB_pointSpec_eq_leafEvalOf composition.outer composition.outerTree
          composition.outerTree_graphLabelEval tuple
          (realization.concreteOuterSourceEncodedOfComposed f) a_out efib.1 hLeft h
      rw [hLabel] at hk
      exact hk
    have hNode := hNodeTable (composition.outerTree.omegaToLeaf tuple a_out ξ_out) h'
    -- `(CBenc b).1` is definitionally `(encodedToDecoded … (CBenc b)).1`.
    change (FunctionDomain.encodedToDecoded composition.outer.targetDomain
        (CBenc (G.right efib.1))).1 _ = _
    rw [hkey, hNode]

/-- Projection-fiber form of the §18 R2 inner-codeword consistency law.
There is no multiplicity-one or label-equality requirement on the representative-based inner-left
codeword: if the chosen representative of a reader label has the same outer projected target
message as the queried edge label, the edge-specialized RM-Hadamard codeword consistency theorem
applies as in the paper. -/
theorem concreteInnerCodeword_consistency_of_composedEncodingEdge_projectionFiberInvariant
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (e : (composition.outer.instanceOf tuple).evalGraph.graph.Edge) :
    realization.concreteInnerLeftCodewordOfReaderOmega f tuple
        ((composition.outer.instanceOf tuple).evalGraph.graph.left e)
        (composition.outerTree.readerOmega tuple
          ((composition.outer.instanceOf tuple).evalGraph.graph.label e)) =
      realization.concreteInnerRightCodewordOfComposed f tuple
        ((composition.outer.instanceOf tuple).evalGraph.graph.right e) := by
  let _ := realization.fieldF
  let G := (composition.outer.instanceOf tuple).evalGraph.graph
  let CA := realization.concreteOuterCAOfComposed f tuple
  let CB := realization.concreteOuterCBOfComposed f tuple
  let CBenc := realization.concreteOuterEncodedCBOfComposed f tuple
  -- The Def-7.5 label-fiber edge above the reader label of `e`, with `left = left e`.
  let e_fiber :=
    (outerTree_readerOmegaFiberEdge tuple (G.left e)
      (composition.outerTree.readerOmega tuple (G.label e))).1.1
  -- Both leaf codewords are built from encoded right messages; reduce the
  -- goal to the encoded-message form.
  change
    realization.concreteInnerLeftCodeword
        (realization.outerTargetSelectedPolynomialEnc (CBenc (G.right e_fiber)))
        (realization.outerTargetSelectedPolynomialEnc_degree (CBenc (G.right e_fiber))) =
      realization.concreteInnerRightCodeword
        (realization.outerTargetSelectedPolynomialEnc (CBenc (G.right e)))
        (realization.outerTargetSelectedPolynomialEnc_degree (CBenc (G.right e)))
  -- The fiber edge `e_fiber` and `e` have the same reader label, so their
  -- §9.3 projections agree (projection-fiber-invariance), and §9.3 satisfaction identifies each
  -- projection with the encoded right message; hence `C_{B_out}(right e_fiber)` and
  -- `C_{B_out}(right e)` have the same underlying decoded function, so their selected encoded
  -- polynomials evaluate identically.
  have hLeftFiber :
      composition.outerTree.readerOmega tuple (G.label e_fiber) =
        composition.outerTree.readerOmega tuple (G.label e) :=
    (outerTree_readerOmegaFiberEdge tuple (G.left e)
      (composition.outerTree.readerOmega tuple (G.label e))).2
  have hLeftEq : G.left e_fiber = G.left e :=
    (outerTree_readerOmegaFiberEdge tuple (G.left e)
      (composition.outerTree.readerOmega tuple (G.label e))).1.2
  have hSatE : G.SatisfiesEdgeUnder CA CB e :=
    (realization.concreteOuterEncoding_satisfies_reads_of_composed f tuple e).1
  have hSatF : G.SatisfiesEdgeUnder CA CB e_fiber :=
    (realization.concreteOuterEncoding_satisfies_reads_of_composed f tuple e_fiber).1
  have hProjE : G.proj (G.left e) (CA (G.left e)) (G.label e) = CB (G.right e) := hSatE.2
  have hProjF :
      G.proj (G.left e_fiber) (CA (G.left e_fiber)) (G.label e_fiber) = CB (G.right e_fiber) :=
    hSatF.2
  -- Projection-fiber invariance: same reader label ⇒ same projection (after `left` alignment).
  have hFiberInv :
      G.proj (G.left e) (CA (G.left e)) (G.label e_fiber) =
        G.proj (G.left e) (CA (G.left e)) (G.label e) :=
    section18ProjectionFiberInvariant_of_readerOmega_injective composition tuple (G.left e)
      (CA (G.left e)) (G.label e_fiber) (G.label e) hLeftFiber
  -- Chain: CB(right e_fiber) = proj(...,label e_fiber) = proj(...,label e) = CB(right e).
  have hCBeq : CB (G.right e_fiber) = CB (G.right e) := by
    have hF' : G.proj (G.left e) (CA (G.left e)) (G.label e_fiber) = CB (G.right e_fiber) := by
      rw [← hLeftEq]; exact hProjF
    rw [← hF', hFiberInv, hProjE]
  -- `CB = encodedToDecoded ∘ CBenc`, so `hCBeq` is exactly the encoded-decoded message equality.
  have hDecEq :
      FunctionDomain.encodedToDecoded composition.outer.targetDomain (CBenc (G.right e_fiber)) =
        FunctionDomain.encodedToDecoded composition.outer.targetDomain (CBenc (G.right e)) :=
    hCBeq
  have hEval :
      ∀ p : Fin composition.outer.target.dimension → realization.F,
        MvPolynomial.eval p
            (realization.outerTargetSelectedPolynomialEnc (CBenc (G.right e_fiber))) =
          MvPolynomial.eval p
            (realization.outerTargetSelectedPolynomialEnc (CBenc (G.right e))) := by
    intro p
    rw [realization.outerTargetSelectedPolynomialEnc_eval_eq_decoded (CBenc (G.right e_fiber)) p,
      realization.outerTargetSelectedPolynomialEnc_eval_eq_decoded (CBenc (G.right e)) p,
      hDecEq]
  exact realization.concreteInnerCodeword_consistency_of_outerSatisfiedEdge
    (CBenc (G.right e_fiber)) (CBenc (G.right e)) hEval

/-- Projection consistency for the representative-based inner-left codeword.

Reader-label injectivity and the proved projection-fiber invariant discharge
the representative/edge label compatibility requirement.  The edge-specialized
codeword theorem therefore gives the `Section18Geometry.innerCodeword_consistency`
equality without an additional label-compatibility hypothesis. -/
theorem concreteInnerCodeword_consistency_of_composedEncodingEdge_chosenSection
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (e : (composition.outer.instanceOf tuple).evalGraph.graph.Edge) :
    realization.concreteInnerLeftCodewordOfReaderOmega f tuple
        ((composition.outer.instanceOf tuple).evalGraph.graph.left e)
        (composition.outerTree.readerOmega tuple
          ((composition.outer.instanceOf tuple).evalGraph.graph.label e)) =
      realization.concreteInnerRightCodewordOfComposed f tuple
        ((composition.outer.instanceOf tuple).evalGraph.graph.right e) := by
  -- No label-compatibility hypothesis is needed (reader-label injectivity gives it), so the
  -- projection-fiber-invariant form applies directly.
  exact realization.concreteInnerCodeword_consistency_of_composedEncodingEdge_projectionFiberInvariant
    f tuple e

/-- Projection-fiber form of the §18 R2 reading consistency law.
The queried value depends on the representative-selected outer projection, not on the raw
graph label. A projection-fiber invariant therefore suffices to transfer the edge-specialized
reading theorem to the representative-based inner-left codeword used by `Section18Geometry`. -/
theorem concreteInnerLeftCodeword_reading_of_composedEncodingEdge_projectionFiberInvariant
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tupleD : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      realization.composedDomain.Point)
    (e : (composition.outer.instanceOf
        (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.Edge)
    (j : Fin composition.outer.tupleArity) :
    realization.composedValueEquiv
      ((FunctionDomain.encodedToDecoded composition.inner.sourceDomain
          (realization.concreteInnerLeftCodewordOfReaderOmega f
            (fun i j => (realization.composedPointEquiv (tupleD i j)).1)
            ((composition.outer.instanceOf
              (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.left e)
            (composition.outerTree.readerOmega
              (fun i j => (realization.composedPointEquiv (tupleD i j)).1)
              ((composition.outer.instanceOf
                (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.label
                  e)))).1
        (realization.innerPointEquiv.symm
          (composition.outerTree.targetEvalPoints
            (fun i j => (realization.composedPointEquiv (tupleD i j)).1)
            ((composition.outer.instanceOf
              (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.right
                e) j,
            (realization.composedPointEquiv (tupleD
              ((composition.outer.instanceOf
                (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.tupleIndex
                  ((composition.outer.instanceOf
                    (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.right
                      e))
              j)).2))) =
      f.1 (tupleD
        ((composition.outer.instanceOf
          (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.tupleIndex
            ((composition.outer.instanceOf
              (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.right e))
        j) := by
  -- Reading, encoded form, as for the consistency law above:
  -- `concreteInnerLeftCodewordOfReaderOmega` is built from the
  -- encoded fiber-edge right message `CBenc(right e_fiber)`. Apply the encoded reading
  -- transport with `leftEnc = CBenc(right e_fiber)`; its hypothesis `encodedToDecoded leftEnc =
  -- CB(right e)` is the fiber-edge identity `CB(right e_fiber) = CB(right e)` (projection-fiber
  -- invariance + §9.3 satisfaction).  Then `concreteMessageTransport fout = encodedToDecoded f`.
  let _ := realization.fieldF
  let _ := realization.fieldL
  let tuple := fun i j => (realization.composedPointEquiv (tupleD i j)).1
  let G := (composition.outer.instanceOf tuple).evalGraph.graph
  let CA := realization.concreteOuterCAOfComposed f tuple
  let CB := realization.concreteOuterCBOfComposed f tuple
  let CBenc := realization.concreteOuterEncodedCBOfComposed f tuple
  let fout := FunctionDomain.encodedToDecoded composition.outer.sourceDomain
    (realization.concreteOuterSourceEncodedOfComposed f)
  -- The Def-7.5 label-fiber edge above the reader label of `e`, with `left = left e`.
  let e_fiber :=
    (outerTree_readerOmegaFiberEdge tuple (G.left e)
      (composition.outerTree.readerOmega tuple (G.label e))).1.1
  -- Fiber-edge identity `CB(right e_fiber) = CB(right e)` (as for the consistency law).
  have hLeftFiber :
      composition.outerTree.readerOmega tuple (G.label e_fiber) =
        composition.outerTree.readerOmega tuple (G.label e) :=
    (outerTree_readerOmegaFiberEdge tuple (G.left e)
      (composition.outerTree.readerOmega tuple (G.label e))).2
  have hLeftEq : G.left e_fiber = G.left e :=
    (outerTree_readerOmegaFiberEdge tuple (G.left e)
      (composition.outerTree.readerOmega tuple (G.label e))).1.2
  have hSatE : G.SatisfiesEdgeUnder CA CB e :=
    (realization.concreteOuterEncoding_satisfies_reads_of_composed f tuple e).1
  have hReadE : (composition.outer.instanceOf tuple).evalGraph.EdgeReadsUnder CA CB e fout :=
    (realization.concreteOuterEncoding_satisfies_reads_of_composed f tuple e).2
  have hSatF : G.SatisfiesEdgeUnder CA CB e_fiber :=
    (realization.concreteOuterEncoding_satisfies_reads_of_composed f tuple e_fiber).1
  have hProjE : G.proj (G.left e) (CA (G.left e)) (G.label e) = CB (G.right e) := hSatE.2
  have hProjF :
      G.proj (G.left e_fiber) (CA (G.left e_fiber)) (G.label e_fiber) = CB (G.right e_fiber) :=
    hSatF.2
  have hFiberInv :
      G.proj (G.left e) (CA (G.left e)) (G.label e_fiber) =
        G.proj (G.left e) (CA (G.left e)) (G.label e) :=
    section18ProjectionFiberInvariant_of_readerOmega_injective composition tuple (G.left e)
      (CA (G.left e)) (G.label e_fiber) (G.label e) hLeftFiber
  have hCBeq : CB (G.right e_fiber) = CB (G.right e) := by
    have hF' : G.proj (G.left e) (CA (G.left e)) (G.label e_fiber) = CB (G.right e_fiber) := by
      rw [← hLeftEq]; exact hProjF
    rw [← hF', hFiberInv, hProjE]
  have hLeftEnc :
      FunctionDomain.encodedToDecoded composition.outer.targetDomain (CBenc (G.right e_fiber)) =
        CB (G.right e) := hCBeq
  have hbase :=
    realization.concreteInnerLeftCodeword_outerRead_messageTransport_at_composedTuple
      tupleD CA CB e fout hSatE hReadE (CBenc (G.right e_fiber)) hLeftEnc j
  -- `concreteMessageTransport fout = encodedToDecoded f`, so the transport value is `f.1 (...)`.
  have hmt :
      realization.concreteMessageTransport fout =
        FunctionDomain.encodedToDecoded realization.composedDomain f :=
    realization.concreteMessageTransport_outerSourceEncodedOfComposed f
  rw [hmt] at hbase
  -- The goal's inner codeword is by definition the fiber-edge left codeword of `hbase`.
  unfold Lemma95R2RMHadCodeDomainRealization.concreteInnerLeftCodewordOfReaderOmega
  exact hbase

/-- Reading consistency for the representative-based inner-left codeword.
As for `concreteInnerCodeword_consistency_of_composedEncodingEdge_chosenSection`, no
label-compatibility hypothesis is needed: reader-label injectivity and the projection-fiber
invariant reduce it to the edge-specialized reading theorem, which gives the §18 value identity
for the queried outer edge. -/
theorem concreteInnerLeftCodeword_reading_of_composedEncodingEdge_chosenSection
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tupleD : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      realization.composedDomain.Point)
    (e : (composition.outer.instanceOf
        (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.Edge)
    (j : Fin composition.outer.tupleArity) :
    realization.composedValueEquiv
      ((FunctionDomain.encodedToDecoded composition.inner.sourceDomain
          (realization.concreteInnerLeftCodewordOfReaderOmega f
            (fun i j => (realization.composedPointEquiv (tupleD i j)).1)
            ((composition.outer.instanceOf
              (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.left e)
            (composition.outerTree.readerOmega
              (fun i j => (realization.composedPointEquiv (tupleD i j)).1)
              ((composition.outer.instanceOf
                (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.label
                  e)))).1
        (realization.innerPointEquiv.symm
          (composition.outerTree.targetEvalPoints
            (fun i j => (realization.composedPointEquiv (tupleD i j)).1)
            ((composition.outer.instanceOf
              (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.right
                e) j,
            (realization.composedPointEquiv (tupleD
              ((composition.outer.instanceOf
                (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.tupleIndex
                  ((composition.outer.instanceOf
                    (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.right
                      e))
              j)).2))) =
      f.1 (tupleD
        ((composition.outer.instanceOf
          (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.tupleIndex
            ((composition.outer.instanceOf
              (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.right e))
        j) := by
  -- No label-compatibility hypothesis is needed (reader-label injectivity gives it); the
  -- projection-fiber-invariant reading form (encoded) applies directly.
  exact realization.concreteInnerLeftCodeword_reading_of_composedEncodingEdge_projectionFiberInvariant
    f tupleD e j

/-- Projection consistency for the representative-based inner-left codeword.
Despite its name, this needs no multiplicity-one premise: it follows from the chosen-section
theorem `concreteInnerCodeword_consistency_of_composedEncodingEdge_chosenSection`. -/
theorem concreteInnerCodeword_consistency_of_composedEncodingEdge_multiplicityOne
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      composition.outer.sourceDomain.Point)
    (e : (composition.outer.instanceOf tuple).evalGraph.graph.Edge) :
    realization.concreteInnerLeftCodewordOfReaderOmega f tuple
        ((composition.outer.instanceOf tuple).evalGraph.graph.left e)
        (composition.outerTree.readerOmega tuple
          ((composition.outer.instanceOf tuple).evalGraph.graph.label e)) =
      realization.concreteInnerRightCodewordOfComposed f tuple
        ((composition.outer.instanceOf tuple).evalGraph.graph.right e) := by
  exact
    realization.concreteInnerCodeword_consistency_of_composedEncodingEdge_chosenSection
      f tuple e

/-- Reading consistency for the representative-based inner-left codeword: the §18 value identity
for the concrete R2 realization, obtained from the chosen-section theorem
`concreteInnerLeftCodeword_reading_of_composedEncodingEdge_chosenSection`. -/
theorem concreteInnerLeftCodeword_reading_of_composedEncodingEdge_multiplicityOne
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f : realization.composedDomain.Encoded)
    (tupleD : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
      realization.composedDomain.Point)
    (e : (composition.outer.instanceOf
        (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.Edge)
    (j : Fin composition.outer.tupleArity) :
    realization.composedValueEquiv
      ((FunctionDomain.encodedToDecoded composition.inner.sourceDomain
          (realization.concreteInnerLeftCodewordOfReaderOmega f
            (fun i j => (realization.composedPointEquiv (tupleD i j)).1)
            ((composition.outer.instanceOf
              (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.left e)
            (composition.outerTree.readerOmega
              (fun i j => (realization.composedPointEquiv (tupleD i j)).1)
              ((composition.outer.instanceOf
                (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.label
                  e)))).1
        (realization.innerPointEquiv.symm
          (composition.outerTree.targetEvalPoints
            (fun i j => (realization.composedPointEquiv (tupleD i j)).1)
            ((composition.outer.instanceOf
              (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.right
                e) j,
            (realization.composedPointEquiv (tupleD
              ((composition.outer.instanceOf
                (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.tupleIndex
                  ((composition.outer.instanceOf
                    (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.right
                      e))
              j)).2))) =
      f.1 (tupleD
        ((composition.outer.instanceOf
          (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.tupleIndex
            ((composition.outer.instanceOf
              (fun i j => (realization.composedPointEquiv (tupleD i j)).1)).evalGraph.graph.right e))
        j) := by
  exact
    realization.concreteInnerLeftCodeword_reading_of_composedEncodingEdge_chosenSection
      f tupleD e j

/-- R2 `innerCodeword_consistency` at the realized §9.4 source domain: if outer
edge-satisfaction identifies the projected left RM polynomial with the right-vertex RM
polynomial, the concrete inner-left and inner-right RM-Hadamard encoded messages are equal. -/
theorem concreteInnerCodeword_consistency_of_polynomial_eq
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (P Q : (letI := realization.fieldF
      MvPolynomial (Fin composition.outer.target.dimension) realization.F))
    (hPdeg : (letI := realization.fieldF
      P.totalDegree ≤ composition.inner.source.rm.encodingDegree))
    (hQdeg : (letI := realization.fieldF
      Q.totalDegree ≤ composition.inner.source.rm.encodingDegree))
    (hPQ : P = Q) :
    realization.concreteInnerLeftCodeword P hPdeg =
      realization.concreteInnerRightCodeword Q hQdeg := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  apply (FunctionDomain.encodedEquivOfEq realization.inner_sourceDomain_eq_code).injective
  rw [realization.concreteInnerLeftCodeword_eq_code,
    realization.concreteInnerRightCodeword_eq_code]
  exact
    ConcreteInnerRMHad.innerCodeword_consistency_withDegree2
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
      composition.outer.target.dimension
      composition.inner.source.rm.encodingDegree_le_decodingDegree
      realization.vecOf P Q hPdeg hQdeg hPQ

/-- Code-coordinate form of the R2 `reading_consistency` value law: after transporting the
realized inner source and outer target decoded messages to their faithful RM-Hadamard/RM code
domains, equality of their extracted RM values at `p` gives equality of the RM-Hadamard
symbols at `(p,y)`. -/
theorem concreteDecodedReadingConsistency_codeCoords
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : composition.inner.sourceDomain.Decoded)
    (target : composition.outer.targetDomain.Decoded) : by
    let _ := realization.fieldF
    let _ := realization.fieldL
    let _ := realization.fintypeF
    let _ := realization.fintypeL
    let _ := realization.decEqF
    let _ := realization.decEqL
    let finCode := FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin
    let targetCode :=
      FunctionDomain.decodedEquivOfEq realization.outerTargetDomain_eq_rmCode target
    exact
      ∀ (p : Fin composition.outer.target.dimension → realization.F)
        (y : Fin composition.inner.source.extensionDegree → realization.L),
        MvPolynomial.eval p
            (ConcreteInnerRMHad.extractRMHadPolynomialWithDegree realization.vecOf finCode) =
          MvPolynomial.eval p (ConcreteInnerRMHad.extractRMPolynomialWithDegree targetCode) →
        finCode.1 (p, y) =
          (ConcreteInnerRMHad.messageTransportDecodedWithDegree
            (F := realization.F) (L := realization.L)
            (τ := composition.inner.source.extensionDegree)
            composition.inner.source.rm.decodingDegree composition.outer.target.dimension
            realization.vecOf targetCode).1 (p, y) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  dsimp
  intro p y hRM
  exact
    ConcreteInnerRMHad.decoded_reading_consistency_withDegree
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      (degree := composition.inner.source.rm.decodingDegree)
      (w := composition.outer.target.dimension)
      (vecOf := realization.vecOf)
      (fin := FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin)
      (fout := FunctionDomain.decodedEquivOfEq realization.outerTargetDomain_eq_rmCode target)
      (p := p) (y := y) hRM

/-- Code-coordinate form of the R2 `satisfaction_consistency` construction: a decoded inner
RM-Hadamard message determines the Hadamard node assignment, by extracting its RM polynomial and
evaluating that polynomial along the given path-point map. This is the algebraic part of the §18
satisfaction step; the `Section18Geometry` field takes `pointOf` to be the `pointSpec`/`nodeAt` map
of the outer tree. -/
theorem concreteDecodedSatisfactionConsistency_codeCoords
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (fin : composition.inner.sourceDomain.Decoded) : by
    let _ := realization.fieldF
    let _ := realization.fieldL
    let _ := realization.fintypeF
    let _ := realization.fintypeL
    let _ := realization.decEqF
    let _ := realization.decEqL
    let finCode := FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin
    exact
      ∀ (Node : Type*)
        (pointOf : Node → (Fin composition.outer.target.dimension → realization.F))
        (y : Fin composition.inner.source.extensionDegree → realization.L),
        ∃ nodeVal : Node → realization.L,
          ∀ node : Node, finCode.1 (pointOf node, y) = nodeVal node := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  dsimp
  intro Node pointOf y
  let innerCode :
      FunctionDomain :=
    ConcreteInnerRMHad.codeInnerDomWithDegree
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.decodingDegree composition.outer.target.dimension
      realization.vecOf
  let finCode : innerCode.Decoded :=
    FunctionDomain.decodedEquivOfEq realization.inner_sourceDomain_eq_code fin
  let extracted :
      MvPolynomial (Fin composition.outer.target.dimension) realization.F :=
    ConcreteInnerRMHad.extractRMHadPolynomialWithDegree realization.vecOf finCode
  let nodeVal : Node → realization.L :=
    fun node =>
      ConcreteInnerRMHad.hadamardNodeValueWithDegree
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        (w := composition.outer.target.dimension)
        realization.vecOf extracted pointOf y node
  refine ⟨nodeVal, ?_⟩
  intro node
  have hpoint :
      finCode.1 (pointOf node, y) =
        ConcreteInnerRMHad.hadamardNodeValueWithDegree
          (F := realization.F) (L := realization.L)
          (τ := composition.inner.source.extensionDegree)
          (w := composition.outer.target.dimension)
          realization.vecOf extracted pointOf y node := by
    exact
      ConcreteInnerRMHad.decoded_satisfaction_consistency_withDegree
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        (degree := composition.inner.source.rm.decodingDegree)
        (w := composition.outer.target.dimension)
        (vecOf := realization.vecOf)
        (fin := finCode)
        (pointOf := pointOf)
        (y := y)
        (node := node)
  change finCode.1 (pointOf node, y) = nodeVal node
  exact hpoint

/-- The faithful §9.4 inner code domain has a concrete source point. -/
theorem innerCodeDomain_point_nonempty
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    Nonempty realization.innerCodeDomain.Point := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  change
    Nonempty
      (ConcreteInnerRMHad.codeInnerDomWithDegree
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        composition.inner.source.rm.decodingDegree composition.outer.target.dimension
        realization.vecOf).Point
  exact
    ConcreteInnerRMHad.codeInnerDomWithDegree_point_nonempty
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.decodingDegree composition.outer.target.dimension
      realization.vecOf

/-- The faithful §9.4 inner code domain has a concrete decoded codeword. -/
theorem innerCodeDomain_decoded_nonempty
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    Nonempty realization.innerCodeDomain.Decoded := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  change
    Nonempty
      (ConcreteInnerRMHad.codeInnerDomWithDegree
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        composition.inner.source.rm.decodingDegree composition.outer.target.dimension
        realization.vecOf).Decoded
  exact
    ConcreteInnerRMHad.codeInnerDomWithDegree_decoded_nonempty
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.decodingDegree composition.outer.target.dimension
      realization.vecOf

/-- The realized §9.4 inner source domain has a source point, transported from the
faithful RM-Hadamard code-domain realization. -/
theorem inner_sourceDomain_point_nonempty
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    Nonempty composition.inner.sourceDomain.Point := by
  rw [realization.inner_sourceDomain_eq_code]
  exact realization.innerCodeDomain_point_nonempty

/-- The realized §9.4 inner source domain has a decoded codeword, transported from the
faithful RM-Hadamard code-domain realization. -/
theorem inner_sourceDomain_decoded_nonempty
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    Nonempty composition.inner.sourceDomain.Decoded := by
  rw [realization.inner_sourceDomain_eq_code]
  exact realization.innerCodeDomain_decoded_nonempty

/-- The composed faithful RM-Hadamard source code domain has a concrete source point. -/
theorem composedCodeDomain_point_nonempty
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    Nonempty realization.composedCodeDomain.Point := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  change
    Nonempty
      (ConcreteInnerRMHad.codeInnerDomWithDegree
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        input.input.source.rm.decodingDegree composition.outer.source.dimension
        realization.vecOf).Point
  exact
    ConcreteInnerRMHad.codeInnerDomWithDegree_point_nonempty
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      input.input.source.rm.decodingDegree composition.outer.source.dimension realization.vecOf

/-- The composed faithful RM-Hadamard source code domain has a concrete decoded codeword. -/
theorem composedCodeDomain_decoded_nonempty
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    Nonempty realization.composedCodeDomain.Decoded := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  change
    Nonempty
      (ConcreteInnerRMHad.codeInnerDomWithDegree
        (F := realization.F) (L := realization.L)
        (τ := composition.inner.source.extensionDegree)
        input.input.source.rm.decodingDegree composition.outer.source.dimension
        realization.vecOf).Decoded
  exact
    ConcreteInnerRMHad.codeInnerDomWithDegree_decoded_nonempty
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      input.input.source.rm.decodingDegree composition.outer.source.dimension realization.vecOf

/-- The realized composed source domain has a source point. -/
theorem composedDomain_point_nonempty
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    Nonempty realization.composedDomain.Point := by
  rw [realization.composedDomain_eq_code]
  exact realization.composedCodeDomain_point_nonempty

/-- The realized composed source domain has a decoded codeword. -/
theorem composedDomain_decoded_nonempty
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    Nonempty realization.composedDomain.Decoded := by
  rw [realization.composedDomain_eq_code]
  exact realization.composedCodeDomain_decoded_nonempty

/-- The stored code-domain agreement constant has exactly the paper's inner BAD₂ bound. -/
theorem innerCodeRelativeDistance_le
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition) :
    realization.innerAgreementConstant ≤
      (composition.inner.source.rm.decodingDegree : ℝ) /
          (composition.inner.source.rm.fieldCard : ℝ) +
        1 / (composition.inner.source.subfieldCard : ℝ) := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  unfold innerAgreementConstant
  rw [← realization.inner_fieldCard_eq, ← realization.inner_subfieldCard_eq]
  exact ConcreteInnerRMHad.innerCodeRelativeDistanceWithDegree_le_refl
    (F := realization.F) (L := realization.L) composition.inner.source.rm.decodingDegree

/-- The faithful code-domain BAD₂ theorem, in the exact degree-`d'` form used by §18. -/
theorem codeInnerDom_relativeDistance
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f g : realization.innerCodeDomain.Decoded)
    (hfg : f ≠ g) :
    Probability.eventProb
        (fun p : realization.innerCodeDomain.Point => f.1 p = g.1 p)
      ≤ realization.innerAgreementConstant := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  change
    Probability.eventProb
        (fun p :
          (ConcreteInnerRMHad.codeInnerDomWithDegree
            (F := realization.F) (L := realization.L)
            (τ := composition.inner.source.extensionDegree)
            composition.inner.source.rm.decodingDegree composition.outer.target.dimension
            realization.vecOf).Point => f.1 p = g.1 p)
      ≤ ConcreteInnerRMHad.innerCodeRelativeDistanceConstWithDegree realization.F realization.L
          composition.inner.source.rm.decodingDegree
  exact
    ConcreteInnerRMHad.inner_code_relative_distance_faithful_withDegree
      (F := realization.F) (L := realization.L)
      (τ := composition.inner.source.extensionDegree)
      composition.inner.source.rm.decodingDegree composition.outer.target.dimension
      realization.vecOf realization.vecOf_injective f g hfg

/-- The realized §9.4 inner source domain has the paper's BAD₂ pairwise-agreement bound,
transported from the faithful RM-Hadamard code domain. -/
theorem inner_sourceDomain_relativeDistance
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {composition : Section18CompositionInput}
    (realization : Lemma95R2RMHadCodeDomainRealization input composition)
    (f g : composition.inner.sourceDomain.Decoded) (hfg : f ≠ g) :
    Probability.eventProb (fun p : composition.inner.sourceDomain.Point => f.1 p = g.1 p)
      ≤ realization.innerAgreementConstant := by
  let _ := realization.fieldF
  let _ := realization.fieldL
  let _ := realization.fintypeF
  let _ := realization.fintypeL
  let _ := realization.decEqF
  let _ := realization.decEqL
  have hsrc :
      composition.inner.sourceDomain = realization.innerCodeDomain :=
    realization.inner_sourceDomain_eq_code
  let codeDom : FunctionDomain := realization.innerCodeDomain
  let fCode : codeDom.Decoded := FunctionDomain.decodedEquivOfEq hsrc f
  let gCode : codeDom.Decoded := FunctionDomain.decodedEquivOfEq hsrc g
  have hfgCode : fCode ≠ gCode := by
    intro h
    exact hfg ((FunctionDomain.decodedEquivOfEq hsrc).injective h)
  have hprob :
      Probability.eventProb (fun p : composition.inner.sourceDomain.Point => f.1 p = g.1 p) =
        Probability.eventProb (fun p : codeDom.Point => fCode.1 p = gCode.1 p) := by
    refine Probability.eventProb_equiv (FunctionDomain.pointEquivOfEq hsrc)
      (fun p : composition.inner.sourceDomain.Point => f.1 p = g.1 p)
      (fun p : codeDom.Point => fCode.1 p = gCode.1 p) ?_
    intro p
    dsimp [fCode, gCode, codeDom]
    rw [FunctionDomain.decodedEquivOfEq_apply, FunctionDomain.decodedEquivOfEq_apply]
    simp
  calc
    Probability.eventProb (fun p : composition.inner.sourceDomain.Point => f.1 p = g.1 p)
        = Probability.eventProb (fun p : codeDom.Point => fCode.1 p = gCode.1 p) := hprob
    _ ≤ realization.innerAgreementConstant :=
          realization.codeInnerDom_relativeDistance fCode gCode hfgCode

end Lemma95R2RMHadCodeDomainRealization

end

end
end PCP.MRTwoQuery
