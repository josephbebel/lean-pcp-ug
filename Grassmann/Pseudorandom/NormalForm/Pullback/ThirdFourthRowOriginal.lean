import Grassmann.Pseudorandom.NormalForm.Pullback.FourwiseKernelOriginal

/-!
# Pulling the third and fourth rows back through the four-wise quotient

The second lifting step for the third and fourth rows of the normal form (18) of
Khot–Minzer–Safra (ECCC TR18-006). The families built in
`Grassmann.Pseudorandom.NormalForm.Pullback.ThirdFourthRow` live in the quotient by the
four-wise intersection of the rows; here they are lifted to the row spaces themselves
(`generatedFactorRowSpace A 2` and `A 3`, called the original rows) and completed by a basis of
the four-wise intersection. The resulting families are linearly independent, span the original
row, and have exactly `i` elements. The same step for the first two rows is in
`Grassmann.Pseudorandom.NormalForm.Pullback.FourwiseKernelOriginal`.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/-- Chosen lift of the completed third row through the common four-wise quotient. -/
noncomputable def NormalForm.Assembly.generatedFactorThirdRowOriginalLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex A U →
      NormalForm.Assembly.generatedFactorRowSpace A 2 :=
  Grassmann.Pseudorandom.submoduleQuotientFamilyLift
    (NormalForm.Assembly.generatedFactorRowSpace A 2)
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
    (NormalForm.Assembly.generatedFactorThirdRowFirstThreePullbackFamily A U
      (NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup))
    (NormalForm.Assembly.generatedFactor_thirdRowFirstThreePullbackFamily_mem_fourwise
      A hUsup)

/-- The chosen third-row original lift maps to the fourwise-quotient pullback family. -/
theorem NormalForm.Assembly.generatedFactor_thirdRowOriginalLift_mkQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex A U) :
    ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
      (NormalForm.Assembly.generatedFactorRowSpace A 2).subtype)
        (NormalForm.Assembly.generatedFactorThirdRowOriginalLift A U hUsup j) =
      NormalForm.Assembly.generatedFactorThirdRowFirstThreePullbackFamily A U
        (NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup) j := by
  exact Grassmann.Pseudorandom.submoduleQuotientFamilyLift_mkQ
    (NormalForm.Assembly.generatedFactorRowSpace A 2)
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
    (NormalForm.Assembly.generatedFactorThirdRowFirstThreePullbackFamily A U
      (NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup))
    (NormalForm.Assembly.generatedFactor_thirdRowFirstThreePullbackFamily_mem_fourwise
      A hUsup) j

/--
The original-row lift of a mixed third-row basis vector maps, under the two quotient maps, to
the sum `p + q` of the matched generated full-variable copies.
-/
theorem NormalForm.Assembly.generatedFactor_thirdRowOriginalLift_mixed_mkQ_mkQ_eq_fullVariable_add
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
        (((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
          (NormalForm.Assembly.generatedFactorRowSpace A 2).subtype)
          (NormalForm.Assembly.generatedFactorThirdRowOriginalLift A U hUsup
            (NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackMixedIndex A U mi))) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) +
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) := by
  rw [NormalForm.Assembly.generatedFactor_thirdRowOriginalLift_mkQ]
  change
    ((NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ.comp
      (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2).subtype)
        (NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedThirdRowIndex A mi)) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) +
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi)
  exact
    NormalForm.Assembly.generatedFactor_thirdRowFirstThreeLift_mixed_mkQ_eq_fullVariable_add
      A hUsup mi

/-- The third-row original pullback family is linearly independent. -/
theorem NormalForm.Assembly.generatedFactor_thirdRowOriginalPullbackFamily_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorOriginalPullbackFamily A 2
        (NormalForm.Assembly.generatedFactorThirdRowOriginalLift A U hUsup)) := by
  let W2 := NormalForm.Assembly.generatedFactorRowSpace A 2
  let H := NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let q := NormalForm.Assembly.generatedFactorThirdRowFirstThreePullbackFamily A U
    (NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup)
  let lift := NormalForm.Assembly.generatedFactorThirdRowOriginalLift A U hUsup
  let kernel := quotientKernelBasisInclusion W2 H
  have hq_ind : LinearIndependent F2 ((H.mkQ.comp W2.subtype) ∘ lift) := by
    simpa [lift, q, W2, H, NormalForm.Assembly.generatedFactorThirdRowOriginalLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_linearIndependent
          W2 H q
          (NormalForm.Assembly.generatedFactor_thirdRowFirstThreePullbackFamily_mem_fourwise
            A hUsup)
          (NormalForm.Assembly.thirdRowPullback_linearIndependent
            A hUdis hUsup)
  have hk_ind : LinearIndependent F2 kernel := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_linearIndependent W2 H
  have hk_span : Submodule.span F2 (Set.range kernel) = H.comap W2.subtype := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_span W2 H
  have hLI :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_linearIndependent
      W2 H lift kernel hq_ind hk_ind (by rw [hk_span])
  change LinearIndependent F2
    (fun s => ((Sum.elim lift kernel s : W2) : Fin (fourRowSpaceDim A) → F2))
  exact hLI

/-- The third-row original pullback family spans the original generated rowspace. -/
theorem NormalForm.Assembly.generatedFactor_thirdRowOriginalPullbackFamily_span_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Submodule.span F2
        (Set.range
          (NormalForm.Assembly.generatedFactorOriginalPullbackFamily A 2
            (NormalForm.Assembly.generatedFactorThirdRowOriginalLift A U hUsup))) =
      NormalForm.Assembly.generatedFactorRowSpace A 2 := by
  let W2 := NormalForm.Assembly.generatedFactorRowSpace A 2
  let H := NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let q := NormalForm.Assembly.generatedFactorThirdRowFirstThreePullbackFamily A U
    (NormalForm.Assembly.generatedFactorThirdRowFirstThreeLift A U hUsup)
  let lift := NormalForm.Assembly.generatedFactorThirdRowOriginalLift A U hUsup
  let kernel := quotientKernelBasisInclusion W2 H
  have hq_span :
      (Submodule.span F2 (Set.range lift)).map (H.mkQ.comp W2.subtype) =
        W2.map H.mkQ := by
    simpa [lift, q, W2, H, NormalForm.Assembly.generatedFactorThirdRowOriginalLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_span
          W2 H q
          (NormalForm.Assembly.generatedFactor_thirdRowFirstThreePullbackFamily_mem_fourwise
            A hUsup)
          (by
            simpa [W2, H, q, NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace]
              using
                NormalForm.Assembly.generatedFactor_thirdRowFirstThreePullbackFamily_span_eq
                  A hUsup)
  have hk_span : H.comap W2.subtype ≤ Submodule.span F2 (Set.range kernel) := by
    dsimp [kernel]
    rw [quotientKernelBasisInclusion_span W2 H]
  have hspan :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_span_eq
      W2 H lift kernel hq_span hk_span
  change Submodule.span F2
      (Set.range
        (fun s => ((Sum.elim lift kernel s : W2) : Fin (fourRowSpaceDim A) → F2))) =
    W2
  exact hspan

/-- The completed third-row original pullback index has exactly `i` rows. -/
theorem NormalForm.Assembly.generatedFactor_thirdRowOriginalPullbackIndex_rowCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Fintype.card
        (NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A 2
          (NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex A U)) =
      i := by
  have hindex :
      Fintype.card
          (NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A 2
            (NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex A U)) =
        Fintype.card
            (NormalForm.Assembly.GeneratedFactorThirdRowFirstThreePullbackIndex A U) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseQuotientKernelPart A 2) := by
    simp only [NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex,
      Fintype.card_sum, Fintype.card_fin]
  have hker :=
    NormalForm.Assembly.generatedFactor_fourwiseQuotientKernelPart_finrank_eq A 2
  have hrow :=
    NormalForm.Assembly.generatedFactor_thirdRowFirstThreePullbackIndex_rowCount
      A hUdis hUsup
  omega

/-- The completed fourth-row fourwise-quotient family lies in the fourth quotient image. -/
theorem NormalForm.Assembly.generatedFactor_fourthRowFirstThreePullbackFamily_mem_fourwise
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (coeffLift :
      FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (coeffKernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hEvalSpan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3)
    (j : NormalForm.Assembly.GeneratedFactorFourthRowFirstThreePullbackIndex
          A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) :
    NormalForm.Assembly.generatedFactorFourthRowFirstThreePullbackFamily A hPairDis
        (NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
          A hPairDis coeffLift coeffKernel hEvalSpan) j ∈
      (NormalForm.Assembly.generatedFactorRowSpace A 3).map
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ := by
  have hmem :
      NormalForm.Assembly.generatedFactorFourthRowFirstThreePullbackFamily A hPairDis
          (NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
            A hPairDis coeffLift coeffKernel hEvalSpan) j ∈
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 := by
    rw [← NormalForm.Assembly.generatedFactor_fourthRowFirstThreePullbackFamily_span_eq
      A coeffLift coeffKernel hEvalSpan]
    exact Submodule.subset_span ⟨j, rfl⟩
  simpa [NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace] using hmem

/-- Chosen lift of the completed fourth row through the common four-wise quotient. -/
noncomputable def NormalForm.Assembly.generatedFactorFourthRowOriginalLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (coeffLift :
      FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (coeffKernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hEvalSpan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :
    NormalForm.Assembly.GeneratedFactorFourthRowFirstThreePullbackIndex
        A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇ →
      NormalForm.Assembly.generatedFactorRowSpace A 3 :=
  Grassmann.Pseudorandom.submoduleQuotientFamilyLift
    (NormalForm.Assembly.generatedFactorRowSpace A 3)
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
    (NormalForm.Assembly.generatedFactorFourthRowFirstThreePullbackFamily A hPairDis
      (NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
        A hPairDis coeffLift coeffKernel hEvalSpan))
    (NormalForm.Assembly.generatedFactor_fourthRowFirstThreePullbackFamily_mem_fourwise
      A coeffLift coeffKernel hEvalSpan)

/-- The chosen fourth-row original lift maps to the fourwise-quotient pullback family. -/
theorem NormalForm.Assembly.generatedFactor_fourthRowOriginalLift_mkQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (coeffLift :
      FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (coeffKernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hEvalSpan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3)
    (j : NormalForm.Assembly.GeneratedFactorFourthRowFirstThreePullbackIndex
          A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) :
    ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
      (NormalForm.Assembly.generatedFactorRowSpace A 3).subtype)
        (NormalForm.Assembly.generatedFactorFourthRowOriginalLift
          A hPairDis coeffLift coeffKernel hEvalSpan j) =
      NormalForm.Assembly.generatedFactorFourthRowFirstThreePullbackFamily A hPairDis
        (NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
          A hPairDis coeffLift coeffKernel hEvalSpan) j := by
  exact Grassmann.Pseudorandom.submoduleQuotientFamilyLift_mkQ
    (NormalForm.Assembly.generatedFactorRowSpace A 3)
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
    (NormalForm.Assembly.generatedFactorFourthRowFirstThreePullbackFamily A hPairDis
      (NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
        A hPairDis coeffLift coeffKernel hEvalSpan))
    (NormalForm.Assembly.generatedFactor_fourthRowFirstThreePullbackFamily_mem_fourwise
      A coeffLift coeffKernel hEvalSpan) j

/-- The fourth-row original pullback family is linearly independent. -/
theorem NormalForm.Assembly.generatedFactor_fourthRowOriginalPullbackFamily_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (coeffLift :
      FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (coeffKernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hEvalLI :
      LinearIndependent F2
        (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
          A hPairDis coeffLift coeffKernel))
    (hEvalSpan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :
    LinearIndependent F2
      (NormalForm.Assembly.generatedFactorOriginalPullbackFamily A 3
        (NormalForm.Assembly.generatedFactorFourthRowOriginalLift
          A hPairDis coeffLift coeffKernel hEvalSpan)) := by
  let W3 := NormalForm.Assembly.generatedFactorRowSpace A 3
  let H := NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let q := NormalForm.Assembly.generatedFactorFourthRowFirstThreePullbackFamily A hPairDis
    (NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
      A hPairDis coeffLift coeffKernel hEvalSpan)
  let lift := NormalForm.Assembly.generatedFactorFourthRowOriginalLift
    A hPairDis coeffLift coeffKernel hEvalSpan
  let kernel := quotientKernelBasisInclusion W3 H
  have hq_ind : LinearIndependent F2 ((H.mkQ.comp W3.subtype) ∘ lift) := by
    simpa [lift, q, W3, H, NormalForm.Assembly.generatedFactorFourthRowOriginalLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_linearIndependent
          W3 H q
          (NormalForm.Assembly.generatedFactor_fourthRowFirstThreePullbackFamily_mem_fourwise
            A coeffLift coeffKernel hEvalSpan)
          (NormalForm.Assembly.fourthRowPullback_linearIndependent
            A coeffLift coeffKernel hEvalLI hEvalSpan)
  have hk_ind : LinearIndependent F2 kernel := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_linearIndependent W3 H
  have hk_span : Submodule.span F2 (Set.range kernel) = H.comap W3.subtype := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_span W3 H
  have hLI :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_linearIndependent
      W3 H lift kernel hq_ind hk_ind (by rw [hk_span])
  change LinearIndependent F2
    (fun s => ((Sum.elim lift kernel s : W3) : Fin (fourRowSpaceDim A) → F2))
  exact hLI

/-- The fourth-row original pullback family spans the original generated rowspace. -/
theorem NormalForm.Assembly.generatedFactor_fourthRowOriginalPullbackFamily_span_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (coeffLift :
      FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (coeffKernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hEvalSpan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :
    Submodule.span F2
        (Set.range
          (NormalForm.Assembly.generatedFactorOriginalPullbackFamily A 3
            (NormalForm.Assembly.generatedFactorFourthRowOriginalLift
              A hPairDis coeffLift coeffKernel hEvalSpan))) =
      NormalForm.Assembly.generatedFactorRowSpace A 3 := by
  let W3 := NormalForm.Assembly.generatedFactorRowSpace A 3
  let H := NormalForm.Assembly.generatedFactorFourwiseIntersection A
  let q := NormalForm.Assembly.generatedFactorFourthRowFirstThreePullbackFamily A hPairDis
    (NormalForm.Assembly.generatedFactorFourthRowFirstThreeLift
      A hPairDis coeffLift coeffKernel hEvalSpan)
  let lift := NormalForm.Assembly.generatedFactorFourthRowOriginalLift
    A hPairDis coeffLift coeffKernel hEvalSpan
  let kernel := quotientKernelBasisInclusion W3 H
  have hq_span :
      (Submodule.span F2 (Set.range lift)).map (H.mkQ.comp W3.subtype) =
        W3.map H.mkQ := by
    simpa [lift, q, W3, H, NormalForm.Assembly.generatedFactorFourthRowOriginalLift]
      using
        Grassmann.Pseudorandom.submoduleQuotientFamilyLift_image_span
          W3 H q
          (NormalForm.Assembly.generatedFactor_fourthRowFirstThreePullbackFamily_mem_fourwise
            A coeffLift coeffKernel hEvalSpan)
          (by
            simpa [W3, H, q, NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace]
              using
                NormalForm.Assembly.generatedFactor_fourthRowFirstThreePullbackFamily_span_eq
                  A coeffLift coeffKernel hEvalSpan)
  have hk_span : H.comap W3.subtype ≤ Submodule.span F2 (Set.range kernel) := by
    dsimp [kernel]
    rw [quotientKernelBasisInclusion_span W3 H]
  have hspan :=
    NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_span_eq
      W3 H lift kernel hq_span hk_span
  change Submodule.span F2
      (Set.range
        (fun s => ((Sum.elim lift kernel s : W3) : Fin (fourRowSpaceDim A) → F2))) =
    W3
  exact hspan

/-- The completed fourth-row original pullback index has exactly `i` rows. -/
theorem NormalForm.Assembly.generatedFactor_fourthRowOriginalPullbackIndex_rowCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (coeffLift :
      FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (coeffKernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hEvalLI :
      LinearIndependent F2
        (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
          A hPairDis coeffLift coeffKernel))
    (hEvalSpan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :
    Fintype.card
        (NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A 3
          (NormalForm.Assembly.GeneratedFactorFourthRowFirstThreePullbackIndex
            A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇)) =
      i := by
  have hindex :
      Fintype.card
          (NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex A 3
            (NormalForm.Assembly.GeneratedFactorFourthRowFirstThreePullbackIndex
              A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇)) =
        Fintype.card
            (NormalForm.Assembly.GeneratedFactorFourthRowFirstThreePullbackIndex
              A hPairDis n₁ n₂ n₃ n₄ n₅ n₆ n₇) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseQuotientKernelPart A 3) := by
    simp only [NormalForm.Assembly.GeneratedFactorOriginalPullbackIndex,
      Fintype.card_sum, Fintype.card_fin]
  have hker :=
    NormalForm.Assembly.generatedFactor_fourwiseQuotientKernelPart_finrank_eq A 3
  have hrow :=
    NormalForm.Assembly.generatedFactor_fourthRowFirstThreePullbackIndex_rowCount
      A coeffLift coeffKernel hEvalLI hEvalSpan
  omega


end

end Grassmann.Pseudorandom
